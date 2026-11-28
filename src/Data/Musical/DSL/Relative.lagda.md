# Relative Semitone DSL

A declarative monophonic melody DSL where each note moves up (`↗ k`),
down (`↘ k`), or stays (`─`) by a number of semitones relative to the
previous pitch.

Categorically, a `RelPhrase` generates a stream of relative `ℤ-Cat`
offsets (`List Art`). Anchoring at a `base : Pitch` with a
chromatic spelling section `ℤ → Pitch` lifts it into
`Piece (TimeCat P) (SoundInterval base)`, with each step an `attack`
and each held note an `attack` followed by `sustain`s.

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
open import Data.Musical.Time using (TimeCat; BeatPoset; BeatTime; beatIdx)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Music using (Sound; rest; attack; sustain; SoundInterval; fromPosetSoundMap)
open import Data.Musical.DSL.Beat using (lookupSound)
import Data.List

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

-- Articulated relative stream: offsets from the base, in semitones.
data Art : Set where
  restA   : Art
  attackA : ℤ → Art
  sustA   : ℤ → Art

-- A note of `k` beats: an attack followed by sustains.
holdArt : ℕ → ℤ → List Art
holdArt zero    _ = []
holdArt (suc k) d = attackA d ∷ replicate k (sustA d)

runRel : ℤ → RelPhrase → List Art × ℤ
runRel cur empty            = [] , cur
runRel cur (step d)         = let next = cur + d in (attackA next ∷ []) , next
runRel cur (hold k d)       = let next = cur + d in holdArt k next , next
runRel cur rest             = (restA ∷ []) , cur
runRel cur (rests k)        = replicate k restA , cur
runRel cur (p ▻ q)          =
  let (xs , cur′) = runRel cur p
      (ys , cur″) = runRel cur′ q
  in (xs ++ ys) , cur″
runRel cur (repeat zero _)    = [] , cur
runRel cur (repeat (suc k) p) =
  let (xs , cur′) = runRel cur p
      (ys , cur″) = runRel cur′ (repeat k p)
  in (xs ++ ys) , cur″

toRelList : RelPhrase → List Art
toRelList = proj₁ ∘ runRel (+ 0)

realise : (ℤ → Pitch) → Pitch → Art → Sound
realise spell base restA        = rest
realise spell base (attackA d)  = attack  (spell (semitones base + d))
realise spell base (sustA d)    = sustain (spell (semitones base + d))

toPieceWith :
  ∀ {o ℓ₁ ℓ₂} {P : Poset o ℓ₁ ℓ₂} →
  (ℤ → Pitch) →
  (Poset.Carrier P → ℕ) →
  (base : Pitch) →
  RelPhrase →
  Piece (TimeCat P) (SoundInterval base)
toPieceWith {P = P} spell idx base ph =
  fromPosetSoundMap {P = P} base
    (lookupSound (Data.List.map (realise spell base) (toRelList ph)) ∘ idx)

toBeatPiece :
  (n : ℕ) (base : Pitch) →
  RelPhrase →
  Piece (BeatTime n) (SoundInterval base)
toBeatPiece n = toPieceWith {P = BeatPoset n} sharpSpell (beatIdx n)
```
