# MusicXML Export

Exports `Piece`s over beat grids to a `parsnip` `XMLDoc` (MusicXML
`score-partwise`) and to `String`.

In `parsnip` (via `Data.Container.FreeMonad`), `XMLDoc = XMLC ⋆ ⊥` is the
initial algebra of the XML element signature, and
`Data.XML.Print.renderXML` is the fold out of it into `String`. The export
proceeds in three steps:

1. **Restrict and sample** (`Data.Musical.Sample`): restrict the piece to
   a finite grid by functor pre-composition and read off `F₀` at each
   step.
2. **Interpret** (`Data.Musical.Events`): turn each voice's `Sound`
   stream into events with durations, cut them at barlines (splitting
   and tying notes that cross one), and decompose each duration into
   notatable note values (whole, dotted half, half, dotted quarter, …).
3. **Unfold** the resulting parts, measures and notes into an `XMLDoc`.

`<divisions>` is the number of time steps per quarter note, so a
duration is always exact. The note *type* is exact whenever a
decomposition into whole/half/quarter/eighth/16th (optionally dotted)
values exists for the chosen subdivision; otherwise (for example 3 steps
per beat) a remainder is written with type `quarter` and its exact
`<duration>`.

```agda
module Data.Musical.Export.MusicXML where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _<ᵇ_; _≤ᵇ_; _≡ᵇ_; _%_)
open import Data.Nat.DivMod using (_/_)
open import Data.Nat.Show as ℕShow using ()
open import Data.Fin using (toℕ)
open import Data.Product using (_×_; _,_)
open import Data.Integer.Show as ℤShow using ()
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; map; length; concatMap; zip; upTo)
open import Data.String using (String)
import Data.String as String

open import Data.XML.AST using (XMLM; XMLDoc)
open import Data.XML.Sanitize using (element; textElement)
open import Data.XML.Print using (renderXML)

open import Data.Musical.Pitch using (Pitch; solfege; octaveNumber)
open import Data.Musical.Pitch.Solfege using (Solfege; Do; Re; Mi; Fa; Sol; La; Ti)
open import Data.Musical.Pitch.Octave using (note)
open import Data.Musical.Pitch.Accidental using (Accidental; natural; flat; sharp)
open import Data.Musical.Time using (BeatTime; SubBeatTime)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Music using (Sound; SoundInterval)
open import Data.Musical.Polyphony using (PolyMusic; splitVoices)
open import Data.Musical.Pitch.Equality using (spelling)
open import Data.Musical.Events
import Data.Musical.Evolution as Evo
open import Data.Musical.Pitch.Equality using (PitchEq)
open import Data.Musical.TimeMaps using (LineTime)
open import Categories.Functor using (Functor)
import Data.Musical.Articulation as Articulation
import Data.Musical.Articulation.Sounds as ArtSounds
open import Data.Musical.Sample

private
  variable
    A : Set

------------------------------------------------------------------------
-- Pitches
------------------------------------------------------------------------

private
  solfegeToStep : Solfege → String
  solfegeToStep Do  = "C"
  solfegeToStep Re  = "D"
  solfegeToStep Mi  = "E"
  solfegeToStep Fa  = "F"
  solfegeToStep Sol = "G"
  solfegeToStep La  = "A"
  solfegeToStep Ti  = "B"

  accidentalToAlter : ∀ {B : Set} → Accidental B → String
  accidentalToAlter (natural _) = "0"
  accidentalToAlter (flat    _) = "-1"
  accidentalToAlter (sharp   _) = "1"

  pitchToXML : Pitch → XMLM A
  pitchToXML p = element "pitch" []
    ( textElement "step"   [] (solfegeToStep (solfege p))
    ∷ textElement "alter"  [] (accidentalToAlter (note p))
    ∷ textElement "octave" [] (ℤShow.show (octaveNumber p))
    ∷ []
    )

------------------------------------------------------------------------
-- Notatable durations
------------------------------------------------------------------------

  -- (k, type, dotted): a value lasting k/4 quarter notes.
  noteValues : List (ℕ × String × Bool)
  noteValues =
      (16 , "whole"   , false)
    ∷ (12 , "half"    , true)
    ∷ (8  , "half"    , false)
    ∷ (6  , "quarter" , true)
    ∷ (4  , "quarter" , false)
    ∷ (3  , "eighth"  , true)
    ∷ (2  , "eighth"  , false)
    ∷ (1  , "16th"    , false)
    ∷ []

  -- A note value (steps, type, dotted).
  Value : Set
  Value = ℕ × String × Bool

  -- Largest note value that fits in `d` steps, with `s` steps per quarter.
  pick : ℕ → ℕ → List (ℕ × String × Bool) → Maybe Value
  pick s d []                   = nothing
  pick s d ((k , ty , dot) ∷ t) =
    let c = (k * s) / 4
    in if ((k * s) % 4 ≡ᵇ 0) ∧ (0 <ᵇ c) ∧ (c ≤ᵇ d)
       then just (c , ty , dot)
       else pick s d t

  -- Greedy decomposition of `d` steps (fuel = d).
  notate : ℕ → ℕ → ℕ → List Value
  notate s zero    d       = []
  notate s (suc f) zero    = []
  notate s (suc f) d@(suc _) with pick s d noteValues
  ... | just v@(c , _) = v ∷ notate s f (d ∸ c)
  ... | nothing        = (d , "quarter" , false) ∷ []

------------------------------------------------------------------------
-- Notes, measures, parts
------------------------------------------------------------------------

  when : ∀ {B : Set} → Bool → List B → List B
  when true  xs = xs
  when false _  = []

  noteXML : Event → Value → Bool → Bool → XMLM A
  noteXML (resting _) (c , ty , dot) _ _ = element "note" []
    ( element "rest" []  []
    ∷ textElement "duration" [] (ℕShow.show c)
    ∷ textElement "type"     [] ty
    ∷ when dot (element "dot" [] [] ∷ [])
    )
  noteXML (sounding p _) (c , ty , dot) tin tout = element "note" []
    ( pitchToXML p
    ∷ textElement "duration" [] (ℕShow.show c)
    ∷ when tin  (element "tie" (("type" , "stop")  ∷ []) [] ∷ [])
   ++ when tout (element "tie" (("type" , "start") ∷ []) [] ∷ [])
   ++ textElement "type" [] ty
    ∷ when dot (element "dot" [] [] ∷ [])
   ++ when tin (notation "stop")
   ++ when tout (notation "start")
    )
    where
      notation : String → List (XMLM A)
      notation ty′ = element "notations" [] (element "tied" (("type" , ty′) ∷ []) [] ∷ []) ∷ []

  cellXML : ℕ → Cell → List (XMLM A)
  cellXML s (cell ev tin tout) = go (notate s (duration ev) (duration ev)) tin
    where
      go : List Value → Bool → List (XMLM A)
      go []        _   = []
      go (v ∷ [])  ti  = noteXML ev v ti tout ∷ []
      go (v ∷ vs)  ti  = noteXML ev v ti true ∷ go vs true

  attributesXML : ℕ → ℕ → XMLM A
  attributesXML beats s = element "attributes" []
    ( textElement "divisions" [] (ℕShow.show s)
    ∷ element "time" []
        ( textElement "beats"     [] (ℕShow.show beats)
        ∷ textElement "beat-type" [] "4"
        ∷ [])
    ∷ [])

  measureXML : ℕ → ℕ → ℕ → List Cell → XMLM A
  measureXML beats s num cells =
    let notes = concatMap (cellXML s) cells
        body  = if num ≡ᵇ 0 then attributesXML beats s ∷ notes else notes
    in element "measure" (("number" , ℕShow.show (suc num)) ∷ []) body

  partId : ℕ → String
  partId v = String._++_ "P" (ℕShow.show (suc v))

  partName : ℕ → ℕ → String
  partName 1 _ = "Melody"
  partName _ v = String._++_ "Voice " (ℕShow.show (suc v))

  partXML : ℕ → ℕ → ℕ → List Sound → XMLM A
  partXML beats s v stream =
    let bars = splitBars (beats * s) (toEvents spelling stream)
    in element "part" (("id" , partId v) ∷ [])
         (map (λ { (i , cells) → measureXML beats s i cells })
              (zip (upTo (length bars)) bars))

  partListEntry : ℕ → ℕ → XMLM A
  partListEntry total v =
    element "score-part" (("id" , partId v) ∷ [])
      (textElement "part-name" [] (partName total v) ∷ [])

-- One part per voice stream; `beats` beats per measure and `s` time steps
-- per beat.
streamsToMusicXML : ℕ → ℕ → List (List Sound) → XMLDoc
streamsToMusicXML beats s streams =
  let total = length streams
      idx   = upTo total
  in element "score-partwise" (("version" , "4.0") ∷ [])
       ( element "part-list" [] (map (partListEntry total) idx)
       ∷ map (λ { (v , st) → partXML beats s v st }) (zip idx streams))

------------------------------------------------------------------------
-- Monophonic, one time step per beat
------------------------------------------------------------------------

soundPieceToMusicXML :
  ∀ m n {zero} → Piece (BeatTime n) (SoundInterval zero) → XMLDoc
soundPieceToMusicXML m n p =
  streamsToMusicXML n 1 (sampleBeats m n (takeMeasures m p) ∷ [])

renderSoundMusicXML :
  ∀ m n {zero} → Piece (BeatTime n) (SoundInterval zero) → String
renderSoundMusicXML m n p = renderXML (soundPieceToMusicXML m n p)

------------------------------------------------------------------------
-- Legal (articulation-checked) pieces
------------------------------------------------------------------------

-- Notation needs the *spelling* equality: a tie joins only notes written
-- identically, so C♯ → D♭ is two notes, not one.
evolutionPieceToMusicXML :
  ∀ m n → Piece (BeatTime n) (Evo.Evolution spelling) → XMLDoc
evolutionPieceToMusicXML m n p =
  streamsToMusicXML n 1 (sampleBeats m n (takeMeasures m p) ∷ [])

renderEvolutionMusicXML :
  ∀ m n → Piece (BeatTime n) (Evo.Evolution spelling) → String
renderEvolutionMusicXML m n p = renderXML (evolutionPieceToMusicXML m n p)

------------------------------------------------------------------------
-- Articulation pieces (`Art`), one step per beat
------------------------------------------------------------------------

-- The first `N` steps of a piece over the line, in bars of `n` beats.
artPieceToMusicXML :
  ℕ → ℕ →
  Functor LineTime (Articulation.Art (PitchEq.setoid spelling)) → XMLDoc
artPieceToMusicXML N n p =
  streamsToMusicXML n 1 (ArtSounds.lineSounds spelling N p ∷ [])

renderArtMusicXML :
  ℕ → ℕ →
  Functor LineTime (Articulation.Art (PitchEq.setoid spelling)) → String
renderArtMusicXML N n p = renderXML (artPieceToMusicXML N n p)

------------------------------------------------------------------------
-- Monophonic, `s` time steps per beat
------------------------------------------------------------------------

subSoundPieceToMusicXML :
  ∀ m n s {zero} → Piece (SubBeatTime n s) (SoundInterval zero) → XMLDoc
subSoundPieceToMusicXML m n s p =
  streamsToMusicXML n s (sampleSubBeats m n s (takeSubMeasures m p) ∷ [])

renderSubSoundMusicXML :
  ∀ m n s {zero} → Piece (SubBeatTime n s) (SoundInterval zero) → String
renderSubSoundMusicXML m n s p = renderXML (subSoundPieceToMusicXML m n s p)

------------------------------------------------------------------------
-- Polyphonic (one part per voice)
------------------------------------------------------------------------

polyPieceToMusicXML : ∀ m n → Piece (BeatTime n) PolyMusic → XMLDoc
polyPieceToMusicXML m n p =
  streamsToMusicXML n 1 (splitVoices (sampleBeats m n (takeMeasures m p)))

renderPolyMusicXML : ∀ m n → Piece (BeatTime n) PolyMusic → String
renderPolyMusicXML m n p = renderXML (polyPieceToMusicXML m n p)
```
