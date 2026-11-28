# Relative Semitone DSL

A declarative monophonic melody DSL where each note moves up (`↗ k`),
down (`↘ k`), or stays (`─`) by a number of semitones relative to the
previous pitch.

Categorically, a `RelPhrase` generates a stream of relative `ℤ-Cat`
offsets (`List (Maybe ℤ)`). Anchoring at a `base : Pitch` with a
chromatic spelling section `ℤ → Pitch` lifts it into
`Piece (TimeCat P) (MaybePitchInterval base)`.

```agda
module Data.Musical.DSL.Relative where

open import Data.Nat as ℕ using (ℕ; zero; suc; _*_)
open import Data.Fin using (Fin; toℕ)
open import Data.Product using (_×_; _,_; proj₁)
open import Data.Integer using (ℤ; +_; -_; _+_)
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe using () renaming (map to mapMaybe)
open import Data.List using (List; []; _∷_; _++_; replicate; foldr)
open import Function using (_∘_)
open import Relation.Binary using (Poset)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Pitch.Solfege using (Solfege; Do; Re; Mi; Fa; Sol; La; Ti)
open import Data.Musical.Pitch.Octave using (octave)
open import Data.Musical.Pitch.Accidental using (Accidental; natural; flat; sharp)
open import Data.Musical.Pitch.Interval using (semitones)
open import Data.Musical.Time using (TimeCat; BeatPoset; BeatTime)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Music using (MaybePitchInterval; fromPosetMap)

------------------------------------------------------------------------
-- Relative Phrase AST
------------------------------------------------------------------------

infixr 5 _▻_

data RelPhrase : Set where
  empty  : RelPhrase
  step   : ℤ → RelPhrase
  hold   : ℕ → ℤ → RelPhrase
  rest   : RelPhrase
  rests  : ℕ → RelPhrase
  _▻_    : RelPhrase → RelPhrase → RelPhrase
  repeat : ℕ → RelPhrase → RelPhrase

phrases : List RelPhrase → RelPhrase
phrases = foldr _▻_ empty

------------------------------------------------------------------------
-- BMP arrow & duration combinators
------------------------------------------------------------------------

↗ : ℕ → RelPhrase
↗ k = step (+ k)

↘ : ℕ → RelPhrase
↘ k = step (- (+ k))

─ : RelPhrase
─ = step (+ 0)

scale : ℕ → RelPhrase → RelPhrase
scale k empty        = empty
scale k (step d)     = hold k d
scale k (hold j d)   = hold (k * j) d
scale k rest         = rests k
scale k (rests j)    = rests (k * j)
scale k (p ▻ q)      = scale k p ▻ scale k q
scale k (repeat j p) = repeat j (scale k p)

♩ ♩₂ ♩₃ ♩₄ : RelPhrase → RelPhrase
♩  = scale 1
♩₂ = scale 2
♩₃ = scale 3
♩₄ = scale 4

rest₂ rest₃ rest₄ : RelPhrase
rest₂ = rests 2
rest₃ = rests 3
rest₄ = rests 4

------------------------------------------------------------------------
-- Chromatic spelling sections (ℤ → Pitch)
------------------------------------------------------------------------

pcSharp : ℕ → Accidental Solfege
pcSharp 0  = natural Do
pcSharp 1  = sharp   Do
pcSharp 2  = natural Re
pcSharp 3  = sharp   Re
pcSharp 4  = natural Mi
pcSharp 5  = natural Fa
pcSharp 6  = sharp   Fa
pcSharp 7  = natural Sol
pcSharp 8  = sharp   Sol
pcSharp 9  = natural La
pcSharp 10 = sharp   La
pcSharp _  = natural Ti

pcFlat : ℕ → Accidental Solfege
pcFlat 0  = natural Do
pcFlat 1  = flat    Re
pcFlat 2  = natural Re
pcFlat 3  = flat    Mi
pcFlat 4  = natural Mi
pcFlat 5  = natural Fa
pcFlat 6  = flat    Sol
pcFlat 7  = natural Sol
pcFlat 8  = flat    La
pcFlat 9  = natural La
pcFlat 10 = flat    Ti
pcFlat _  = natural Ti

spellWith : (ℕ → Accidental Solfege) → ℤ → Pitch
spellWith pc n = octave (n /ℕ 12) (pc (n %ℕ 12))

sharpSpell flatSpell : ℤ → Pitch
sharpSpell = spellWith pcSharp
flatSpell  = spellWith pcFlat

------------------------------------------------------------------------
-- Compilation to relative semitone streams and Pieces
------------------------------------------------------------------------

runRel : ℤ → RelPhrase → List (Maybe ℤ) × ℤ
runRel cur empty            = [] , cur
runRel cur (step d)         = let next = cur + d in (just next ∷ []) , next
runRel cur (hold k d)       = let next = cur + d in replicate k (just next) , next
runRel cur rest             = (nothing ∷ []) , cur
runRel cur (rests k)        = replicate k nothing , cur
runRel cur (p ▻ q)          =
  let (xs , cur′) = runRel cur p
      (ys , cur″) = runRel cur′ q
  in (xs ++ ys) , cur″
runRel cur (repeat zero _)    = [] , cur
runRel cur (repeat (suc k) p) =
  let (xs , cur′) = runRel cur p
      (ys , cur″) = runRel cur′ (repeat k p)
  in (xs ++ ys) , cur″

toRelList : RelPhrase → List (Maybe ℤ)
toRelList = proj₁ ∘ runRel (+ 0)

lookupBeat : List (Maybe ℤ) → ℕ → Maybe ℤ
lookupBeat []       _       = nothing
lookupBeat (x ∷ _)  zero    = x
lookupBeat (_ ∷ xs) (suc n) = lookupBeat xs n

toPieceWith :
  ∀ {o ℓ₁ ℓ₂} {P : Poset o ℓ₁ ℓ₂} →
  (ℤ → Pitch) →
  (Poset.Carrier P → ℕ) →
  (base : Pitch) →
  RelPhrase →
  Piece (TimeCat P) (MaybePitchInterval base)
toPieceWith {P = P} spell idx base ph =
  let baseSemi = semitones base
      stream   = lookupBeat (toRelList ph) ∘ idx
  in fromPosetMap {P = P} base (mapMaybe (λ d → spell (baseSemi + d)) ∘ stream)

beatIndex : (n : ℕ) → ℕ × Fin n → ℕ
beatIndex n (m , j) = m * n ℕ.+ toℕ j

toBeatPiece :
  (n : ℕ) (base : Pitch) →
  RelPhrase →
  Piece (BeatTime n) (MaybePitchInterval base)
toBeatPiece n = toPieceWith {P = BeatPoset n} sharpSpell (beatIndex n)
```
