# MIDI Export

Exports `Piece`s over beat grids to a `MidiFile` using `Data.MIDI.AST`
and `Data.MIDI.Codec`. Every export returns `Maybe`: `nothing` signals
input that has no faithful MIDI representation, instead of silently
producing a different file. Specifically, an export fails if

- a sounding pitch lies outside MIDI's range 0–127 (C4 = 60),
- the division `ppqn` is `0` or does not fit in 15 bits (`≥ 32768`), or
- for sub-beat grids, `s = 0` or `s` does not divide `ppqn`.

A single voice gives a Format 0 file; several voices give a Format 1
file with one track per voice (voice `v` on channel `v mod 16`, tempo
on the first track).

```agda
module Data.Musical.Export.MIDI where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Nat using (ℕ; NonZero; zero; suc; _+_; _*_; _<ᵇ_; _<?_; _%_; _≡ᵇ_)
open import Data.Nat.DivMod using (_/_; m%n<n)
open import Data.Fin as Fin using (Fin; fromℕ<)
open import Data.Integer using (ℤ; +_; -[1+_])
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.List using (List; []; _∷_; length; map; concatMap)
open import Data.Unit using (tt)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (toWitness)

open import Categories.Functor using (Functor)

open import Data.MIDI.AST
open import Data.MIDI.Codec using (encodeMidi)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Pitch.Interval using (semitones)
open import Data.Musical.Time using (BeatTime; SubBeatTime)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Music using (Sound; SoundInterval)
open import Data.Musical.Polyphony using (PolyMusic; splitVoices)
open import Data.Musical.Pitch.Equality using (tempered; spelling; spelling⊑tempered)
open import Data.Musical.Events using (Event; sounding; resting; toEvents)
import Data.Musical.Evolution as Evo
import Data.Musical.Evolution.Change as Change
open import Data.Musical.Pitch.Equality using (PitchEq)
open import Data.Musical.TimeMaps using (LineTime)
import Data.Musical.Articulation as Articulation
import Data.Musical.Articulation.Sounds as ArtSounds
open import Categories.Functor using (_∘F_)
open import Data.Musical.Sample

------------------------------------------------------------------------
-- Pitch → MIDI note number (C4 = 60)
------------------------------------------------------------------------

midiNote : Pitch → Maybe Data7
midiNote p with semitones p Data.Integer.+ (+ 12)
... | + n with n <? 128
...   | yes p< = just (fromℕ< p<)
...   | no  _  = nothing
midiNote p | -[1+ _ ] = nothing

------------------------------------------------------------------------
-- Voices → tracks
------------------------------------------------------------------------

private
  instance
    16≢0 : NonZero 16
    16≢0 = _

  channel : ℕ → Channel
  channel v = fromℕ< (m%n<n v 16)

  vel80 vel0 : Data7
  vel80 = fromℕ< {80} {128} (toWitness {a? = 80 <? 128} tt)
  vel0  = fromℕ< {0}  {128} (toWitness {a? = 0 <? 128} tt)

  -- `t` ticks per time step; `acc` is the delta accumulated since the
  -- last emitted event.
  eventsToTrack : Channel → ℕ → ℕ → List Event → Maybe (List TrackEvent)
  eventsToTrack ch t acc []                  = just ((acc at metaEndOfTrack) ∷ [])
  eventsToTrack ch t acc (resting d ∷ es)    = eventsToTrack ch t (acc + d * t) es
  eventsToTrack ch t acc (sounding p d ∷ es) =
    midiNote p >>= λ k →
    eventsToTrack ch t 0 es >>= λ tl →
    just ((acc at noteOn ch k vel80) ∷ ((d * t) at noteOff ch k vel0) ∷ tl)

  tempoHeader : ℕ → List TrackEvent → List TrackEvent
  tempoHeader zero    evs = (0 at metaTempo 500000) ∷ evs
  tempoHeader (suc _) evs = evs

  voiceTracks : ℕ → ℕ → List (List Sound) → Maybe (List Track)
  voiceTracks _ _ []        = just []
  voiceTracks v t (s ∷ ss) =
    eventsToTrack (channel v) t 0 (toEvents tempered s) >>= λ trk →
    voiceTracks (suc v) t ss >>= λ trks →
    just (tempoHeader v trk ∷ trks)

  validDivision : ℕ → Bool
  validDivision d = (0 <ᵇ d) ∧ (d <ᵇ 32768)

  assemble : ℕ → List Track → Maybe MidiFile
  assemble ppqn []             = nothing
  assemble ppqn (t ∷ [])       = just (midiFile Fin.zero ppqn (t ∷ []))
  assemble ppqn ts@(_ ∷ _ ∷ _) = just (midiFile (Fin.suc Fin.zero) ppqn ts)

  -- `s` time steps per beat and `ppqn` ticks per beat.
  streamsToMidi : ℕ → ℕ → List (List Sound) → Maybe MidiFile
  streamsToMidi ppqn zero    _       = nothing
  streamsToMidi ppqn (suc s) streams with validDivision ppqn ∧ (ppqn % suc s ≡ᵇ 0)
  ... | false = nothing
  ... | true  = voiceTracks 0 (ppqn / suc s) streams >>= assemble ppqn

------------------------------------------------------------------------
-- Monophonic, one time step per beat
------------------------------------------------------------------------

soundPieceToMidi :
  ∀ m n {zero} → ℕ → Piece (BeatTime n) (SoundInterval zero) → Maybe MidiFile
soundPieceToMidi m n ppqn p =
  streamsToMidi ppqn 1 (sampleBeats m n (takeMeasures m p) ∷ [])

renderSoundMIDI :
  ∀ m n {zero} → ℕ → Piece (BeatTime n) (SoundInterval zero) → Maybe (List Byte)
renderSoundMIDI m n ppqn p = soundPieceToMidi m n ppqn p >>= λ f → just (encodeMidi f)

------------------------------------------------------------------------
-- Legal (articulation-checked) pieces
------------------------------------------------------------------------

-- MIDI needs the *tempered* notion of "same pitch": a tie from C♯ to D♭
-- is a single MIDI note.
evolutionPieceToMidi :
  ∀ m n → ℕ → Piece (BeatTime n) (Evo.Evolution tempered) → Maybe MidiFile
evolutionPieceToMidi m n ppqn p =
  streamsToMidi ppqn 1 (sampleBeats m n (takeMeasures m p) ∷ [])

-- A spelled piece reaches MIDI through the change-of-equality functor.
spelledPieceToMidi :
  ∀ m n → ℕ → Piece (BeatTime n) (Evo.Evolution spelling) → Maybe MidiFile
spelledPieceToMidi m n ppqn p =
  evolutionPieceToMidi m n ppqn
    (Change.change spelling tempered spelling⊑tempered ∘F p)

------------------------------------------------------------------------
-- Articulation pieces (`Art`), one step per beat
------------------------------------------------------------------------

-- The first `N` steps of a piece over the line of steps. Tempered
-- equality: the holds are the ties.
artPieceToMidi :
  ℕ → ℕ →
  Functor LineTime (Articulation.Art (PitchEq.setoid tempered)) → Maybe MidiFile
artPieceToMidi N ppqn p =
  streamsToMidi ppqn 1 (ArtSounds.lineSounds tempered N p ∷ [])

------------------------------------------------------------------------
-- Monophonic, `s` time steps per beat (`s` must divide `ppqn`)
------------------------------------------------------------------------

subSoundPieceToMidi :
  ∀ m n s {zero} → ℕ → Piece (SubBeatTime n s) (SoundInterval zero) → Maybe MidiFile
subSoundPieceToMidi m n s ppqn p =
  streamsToMidi ppqn s (sampleSubBeats m n s (takeSubMeasures m p) ∷ [])

renderSubSoundMIDI :
  ∀ m n s {zero} → ℕ → Piece (SubBeatTime n s) (SoundInterval zero) → Maybe (List Byte)
renderSubSoundMIDI m n s ppqn p = subSoundPieceToMidi m n s ppqn p >>= λ f → just (encodeMidi f)

------------------------------------------------------------------------
-- Polyphonic (Format 1, one track per voice)
------------------------------------------------------------------------

polyPieceToMidi :
  ∀ m n → ℕ → Piece (BeatTime n) PolyMusic → Maybe MidiFile
polyPieceToMidi m n ppqn p =
  streamsToMidi ppqn 1 (splitVoices (sampleBeats m n (takeMeasures m p)))

renderPolyMIDI :
  ∀ m n → ℕ → Piece (BeatTime n) PolyMusic → Maybe (List Byte)
renderPolyMIDI m n ppqn p = polyPieceToMidi m n ppqn p >>= λ f → just (encodeMidi f)
```
