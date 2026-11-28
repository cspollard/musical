# MIDI Export

Exports a finite `Piece (BeatTime n) (MaybePitchInterval zero)` to a
`MidiFile` (Format 0, 1 track) using `Data.MIDI.AST` and `Data.MIDI.Codec`.

```agda
module Data.Musical.Export.MIDI where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _<?_)
open import Data.Fin using (Fin; toℕ; fromℕ<)
open import Data.Product using (_×_; _,_)
open import Data.Integer using (ℤ; +_; ∣_∣)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; concatMap)
open import Data.Vec using (toList; allFin)
open import Data.Unit using (tt)
open import Relation.Nullary using (yes; no)
open import Relation.Nullary.Decidable using (toWitness)

open import Categories.Functor using (Functor)

open import Data.MIDI.AST
open import Data.MIDI.Codec using (encodeMidi)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Pitch.Interval using (semitones)
open import Data.Musical.Time using (BeatTime)
open import Data.Musical.Piece using (Piece; reindexTime)
open import Data.Musical.Music using (MaybePitchInterval; Sound; rest; attack; sustain; SoundInterval)
open import Data.Musical.Export.MusicXML using (FinBeatTime; embedFinBeat; takeMeasures)

------------------------------------------------------------------------
-- Pitch → MIDI note number (C4 = 60)
------------------------------------------------------------------------

pitchToMidiNote : Pitch → Data7
pitchToMidiNote p with semitones p Data.Integer.+ (+ 12)
... | + n with n <? 128
...   | yes p< = fromℕ< p<
...   | no  _  = fromℕ< {127} {128} (toWitness {a? = 127 <? 128} tt)
pitchToMidiNote p | Data.Integer.-[1+ _ ] = fromℕ< {0} {128} (toWitness {a? = 0 <? 128} tt)

------------------------------------------------------------------------
-- Piece → MidiFile
------------------------------------------------------------------------

private
  ch0 : Channel
  ch0 = fromℕ< {0} {16} (toWitness {a? = 0 <? 16} tt)

  vel80 : Data7
  vel80 = fromℕ< {80} {128} (toWitness {a? = 80 <? 128} tt)

  vel0 : Data7
  vel0 = fromℕ< {0} {128} (toWitness {a? = 0 <? 128} tt)

  beatsToEvents : ℕ → ℕ → List (Maybe Pitch) → List TrackEvent
  beatsToEvents ppqn acc []              = (acc at metaEndOfTrack) ∷ []
  beatsToEvents ppqn acc (nothing ∷ xs)  = beatsToEvents ppqn (acc + ppqn) xs
  beatsToEvents ppqn acc (just p  ∷ xs)  =
    let k = pitchToMidiNote p
    in (acc at noteOn ch0 k vel80) ∷
       (ppqn at noteOff ch0 k vel0) ∷
       beatsToEvents ppqn 0 xs

  consumeSustains : ℕ → List Sound → ℕ × List Sound
  consumeSustains dur (sustain _ ∷ xs) = consumeSustains (dur + 1) xs
  consumeSustains dur xs               = dur , xs

  soundsToEvents : ℕ → ℕ → ℕ → List Sound → List TrackEvent
  soundsToEvents _    _    acc []               = (acc at metaEndOfTrack) ∷ []
  soundsToEvents zero _    acc _                = (acc at metaEndOfTrack) ∷ []
  soundsToEvents (suc f) ppqn acc (rest ∷ xs)   = soundsToEvents f ppqn (acc + ppqn) xs
  soundsToEvents (suc f) ppqn acc (sustain _ ∷ xs) = soundsToEvents f ppqn (acc + ppqn) xs
  soundsToEvents (suc f) ppqn acc (attack p ∷ xs)  =
    let (durBeats , restEvents) = consumeSustains 1 xs
        k = pitchToMidiNote p
    in (acc at noteOn ch0 k vel80) ∷
       ((durBeats * ppqn) at noteOff ch0 k vel0) ∷
       soundsToEvents f ppqn 0 restEvents

finSoundPieceToMidi :
  ∀ m n {zero} →
  ℕ →
  Piece (FinBeatTime m n) (SoundInterval zero) →
  MidiFile
finSoundPieceToMidi m n ppqn p =
  let beats = concatMap
                (λ i → Data.List.map (λ j → Functor.F₀ p (i , j)) (toList (allFin n)))
                (toList (allFin m))
      trk   = (0 at metaTempo 500000) ∷ soundsToEvents (Data.List.length beats) ppqn 0 beats
  in midiFile (fromℕ< {0} {3} (toWitness {a? = 0 <? 3} tt)) ppqn (trk ∷ [])

soundPieceToMidi :
  ∀ m n {zero} →
  ℕ →
  Piece (BeatTime n) (SoundInterval zero) →
  MidiFile
soundPieceToMidi m n ppqn p = finSoundPieceToMidi m n ppqn (reindexTime (embedFinBeat m n) p)

renderSoundMIDI :
  ∀ m n {zero} →
  ℕ →
  Piece (BeatTime n) (SoundInterval zero) →
  List Byte
renderSoundMIDI m n ppqn p = encodeMidi (soundPieceToMidi m n ppqn p)

finPieceToMidi :
  ∀ m n {zero} →
  ℕ →
  Piece (FinBeatTime m n) (MaybePitchInterval zero) →
  MidiFile
finPieceToMidi m n ppqn p =
  let beats = concatMap
                (λ i → Data.List.map (λ j → Functor.F₀ p (i , j)) (toList (allFin n)))
                (toList (allFin m))
      trk   = (0 at metaTempo 500000) ∷ beatsToEvents ppqn 0 beats
  in midiFile (fromℕ< {0} {3} (toWitness {a? = 0 <? 3} tt)) ppqn (trk ∷ [])

pieceToMidi :
  ∀ m n {zero} →
  ℕ →
  Piece (BeatTime n) (MaybePitchInterval zero) →
  MidiFile
pieceToMidi m n ppqn p = finPieceToMidi m n ppqn (takeMeasures m p)

renderMIDI :
  ∀ m n {zero} →
  ℕ →
  Piece (BeatTime n) (MaybePitchInterval zero) →
  List Byte
renderMIDI m n ppqn p = encodeMidi (pieceToMidi m n ppqn p)
```
