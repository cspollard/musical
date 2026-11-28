# MusicXML Export

Exports a `Piece (BeatTime n) (MaybePitchInterval zero)` (restricted to
the first `m` measures via `embedFinBeat`) to a `parsnip` `XMLDoc`
(MusicXML `score-partwise`) and `String`.

In `parsnip` (via `Data.Container.FreeMonad`), `XMLC` is a `Container`
whose extension `⟦ XMLC ⟧ : Set → Set` is a polynomial endofunctor, and
`XMLDoc = XMLC ⋆ ⊥` is the initial `⟦ XMLC ⟧`-algebra `μ⟦ XMLC ⟧` (ground
terms over the XML element signature). Converting a `Piece` to MusicXML
proceeds in three categorical steps:

1. **Functorial restriction + sampling (`Piece → Score`):**
   `embedFinBeat m n : Functor (FinBeatTime m n) (BeatTime n)` embeds a
   finite `m`-measure × `n`-beat grid into `BeatTime n`, so
   `takeMeasures m = reindexTime (embedFinBeat m n)` restricts any `Piece`
   by functor pre-composition. Extracting `Functor.F₀` on `Fin m × Fin n`
   forgets the interval morphisms (`F₁`) and yields a finite `Set`-level
   score table.
2. **Unfold / anamorphism into `XMLDoc` (`Score → μ⟦ XMLC ⟧`):**
   The score/part/measure/note hierarchy acts as a finite-depth
   `⟦ XMLC ⟧`-coalgebra, unfolding uniquely into the initial `⟦ XMLC ⟧`-algebra
   `XMLDoc`.
3. **Fold / catamorphism to `String` (`μ⟦ XMLC ⟧ → String`):**
   `Data.XML.Print.renderXML` is the catamorphism out of `XMLDoc` into
   the `String` / `List Char` monoid.

```agda
module Data.Musical.Export.MusicXML where

open import Level using (0ℓ; lift)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Show as ℕShow using ()
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties as Fin using ()
open import Data.Vec using (Vec; toList; allFin)
open import Data.Product using (_×_; _,_; map₁)
open import Data.Sum using (inj₁; inj₂)
open import Data.Product.Relation.Binary.Lex.NonStrict using (×-poset)
open import Data.Integer using (ℤ)
open import Data.Integer.Show as ℤShow using ()
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; map)
open import Data.String using (String)
open import Data.Unit using (tt)
open import Function using (_∘_)
open import Relation.Binary using (Poset)
open import Relation.Binary.PropositionalEquality using (cong)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)

open import Data.XML.AST using (XMLM; XMLDoc)
open import Data.XML.Sanitize using (element; textElement)
open import Data.XML.Print using (renderXML)

open import Data.Musical.Pitch using (Pitch; solfege; octaveNumber)
open import Data.Musical.Pitch.Solfege using (Solfege; Do; Re; Mi; Fa; Sol; La; Ti)
open import Data.Musical.Pitch.Octave using (note)
open import Data.Musical.Pitch.Accidental using (Accidental; natural; flat; sharp)
open import Data.Musical.Time using (TimeCat; BeatTime)
open import Data.Musical.Piece using (Piece; reindexTime)
open import Data.Musical.Music using (MaybePitchInterval; Sound; rest; attack; sustain; SoundInterval)

------------------------------------------------------------------------
-- Finite time restriction
------------------------------------------------------------------------

FinBeatPoset : ℕ → ℕ → Poset 0ℓ 0ℓ 0ℓ
FinBeatPoset m n = ×-poset (Fin.≤-poset m) (Fin.≤-poset n)

FinBeatTime : ℕ → ℕ → Category 0ℓ 0ℓ 0ℓ
FinBeatTime m n = TimeCat (FinBeatPoset m n)

embedFinBeat : ∀ m n → Functor (FinBeatTime m n) (BeatTime n)
embedFinBeat m n = record
  { F₀           = λ { (i , j) → toℕ i , j }
  ; F₁           = λ { (inj₁ (i≤i′ , i≢i′)) → inj₁ (i≤i′ , i≢i′ ∘ Fin.toℕ-injective)
                     ; (inj₂ (i≡i′ , j≤j′)) → inj₂ (cong toℕ i≡i′ , j≤j′)
                     }
  ; identity     = lift tt
  ; homomorphism = lift tt
  ; F-resp-≈     = λ _ → lift tt
  }

takeMeasures :
  ∀ m {n zero} →
  Piece (BeatTime n) (MaybePitchInterval zero) →
  Piece (FinBeatTime m n) (MaybePitchInterval zero)
takeMeasures m {n} = reindexTime (embedFinBeat m n)

------------------------------------------------------------------------
-- MusicXML serialization via parsnip
------------------------------------------------------------------------

private
  variable
    A : Set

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

eventToXML : Maybe Pitch → XMLM A
eventToXML (just p) = element "note" []
  ( pitchToXML p
  ∷ textElement "duration" [] "1"
  ∷ textElement "type"     [] "quarter"
  ∷ []
  )
eventToXML nothing = element "note" []
  ( element "rest" [] []
  ∷ textElement "duration" [] "1"
  ∷ textElement "type"     [] "quarter"
  ∷ []
  )

attributesXML : ℕ → XMLM A
attributesXML beats = element "attributes" []
  ( textElement "divisions" [] "1"
  ∷ element "time" []
      ( textElement "beats"     [] (ℕShow.show beats)
      ∷ textElement "beat-type" [] "4"
      ∷ []
      )
  ∷ []
  )

measureToXML : ℕ → ℕ → Bool → List (Maybe Pitch) → XMLM A
measureToXML num beats isFirst events =
  let notes = map eventToXML events
      body  = if isFirst then attributesXML beats ∷ notes else notes
  in element "measure" (("number" , ℕShow.show (suc num)) ∷ []) body

isZero : ℕ → Bool
isZero zero    = true
isZero (suc _) = false

finPieceToMusicXML :
  ∀ m n {zero} →
  Piece (FinBeatTime m n) (MaybePitchInterval zero) →
  XMLDoc
finPieceToMusicXML m n p =
  let measures = map (λ i → measureToXML (toℕ i) n (isZero (toℕ i))
                              (map (λ j → Functor.F₀ p (i , j)) (toList (allFin n))))
                     (toList (allFin m))
      partList = element "part-list" []
                   ( element "score-part" (("id" , "P1") ∷ [])
                       (textElement "part-name" [] "Melody" ∷ [])
                   ∷ []
                   )
      part     = element "part" (("id" , "P1") ∷ []) measures
  in element "score-partwise" (("version" , "4.0") ∷ []) (partList ∷ part ∷ [])

pieceToMusicXML :
  ∀ m n {zero} →
  Piece (BeatTime n) (MaybePitchInterval zero) →
  XMLDoc
pieceToMusicXML m n p = finPieceToMusicXML m n (takeMeasures m p)

renderMusicXML :
  ∀ m n {zero} →
  Piece (BeatTime n) (MaybePitchInterval zero) →
  String
renderMusicXML m n p = renderXML (pieceToMusicXML m n p)

------------------------------------------------------------------------
-- Articulation-aware SoundInterval → MusicXML
------------------------------------------------------------------------

private
  durationToType : ℕ → String
  durationToType 1 = "quarter"
  durationToType 2 = "half"
  durationToType 3 = "half"
  durationToType 4 = "whole"
  durationToType _ = "quarter"

  consumeSustains : ℕ → List Sound → ℕ × List Sound
  consumeSustains dur (sustain _ ∷ xs) = consumeSustains (dur + 1) xs
  consumeSustains dur xs               = dur , xs

  consumeRests : ℕ → List Sound → ℕ × List Sound
  consumeRests dur (rest ∷ xs) = consumeRests (dur + 1) xs
  consumeRests dur xs          = dur , xs

  durationChildren : ℕ → List (XMLM A)
  durationChildren 3 =
    textElement "duration" [] "3" ∷
    textElement "type"     [] "half" ∷
    element "dot" [] [] ∷ []
  durationChildren d =
    textElement "duration" [] (ℕShow.show d) ∷
    textElement "type"     [] (durationToType d) ∷ []

  soundsToXML : ℕ → List Sound → List (XMLM A)
  soundsToXML _       []             = []
  soundsToXML zero    _              = []
  soundsToXML (suc f) (rest ∷ xs)    =
    let (dur , ys) = consumeRests 1 xs
    in element "note" [] (element "rest" [] [] ∷ durationChildren dur) ∷ soundsToXML f ys
  soundsToXML (suc f) (sustain _ ∷ xs) =
    soundsToXML f xs
  soundsToXML (suc f) (attack p ∷ xs) =
    let (dur , ys) = consumeSustains 1 xs
    in element "note" [] (pitchToXML p ∷ durationChildren dur) ∷ soundsToXML f ys

  soundMeasureToXML : ℕ → ℕ → Bool → List Sound → XMLM A
  soundMeasureToXML num beats isFirst events =
    let notes = soundsToXML (Data.List.length events) events
        body  = if isFirst then attributesXML beats ∷ notes else notes
    in element "measure" (("number" , ℕShow.show (suc num)) ∷ []) body

finSoundPieceToMusicXML :
  ∀ m n {zero} →
  Piece (FinBeatTime m n) (SoundInterval zero) →
  XMLDoc
finSoundPieceToMusicXML m n p =
  let measures = map (λ i → soundMeasureToXML (toℕ i) n (isZero (toℕ i))
                              (map (λ j → Functor.F₀ p (i , j)) (toList (allFin n))))
                     (toList (allFin m))
      partList = element "part-list" []
                   ( element "score-part" (("id" , "P1") ∷ [])
                       (textElement "part-name" [] "Melody" ∷ [])
                   ∷ []
                   )
      part     = element "part" (("id" , "P1") ∷ []) measures
  in element "score-partwise" (("version" , "4.0") ∷ []) (partList ∷ part ∷ [])

soundPieceToMusicXML :
  ∀ m n {zero} →
  Piece (BeatTime n) (SoundInterval zero) →
  XMLDoc
soundPieceToMusicXML m n p = finSoundPieceToMusicXML m n (reindexTime (embedFinBeat m n) p)

renderSoundMusicXML :
  ∀ m n {zero} →
  Piece (BeatTime n) (SoundInterval zero) →
  String
renderSoundMusicXML m n p = renderXML (soundPieceToMusicXML m n p)
```
