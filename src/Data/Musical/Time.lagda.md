# Musical Time

Time is modeled as a `Poset`, turned into a thin category via
`Categories.Category.Construction.Thin`. As a concrete example,
`BeatPoset n` pairs a measure number (`ℕ`) with a beat index (`Fin n`)
under the lexicographic order `×-poset`.

```agda
module Data.Musical.Time where

open import Level using (Level; 0ℓ)
open import Data.Nat using (ℕ)
open import Data.Nat.Properties as ℕ using ()
open import Data.Fin.Properties as Fin using ()
open import Data.Product.Relation.Binary.Lex.NonStrict using (×-poset)
open import Relation.Binary using (Poset)

open import Categories.Category using (Category)
open import Categories.Category.Construction.Thin using (Thin)

TimeCat : ∀ {o ℓ₁ ℓ₂} → Poset o ℓ₁ ℓ₂ → Category o ℓ₂ 0ℓ
TimeCat = Thin 0ℓ

BeatPoset : ℕ → Poset 0ℓ 0ℓ 0ℓ
BeatPoset n = ×-poset ℕ.≤-poset (Fin.≤-poset n)

BeatTime : ℕ → Category 0ℓ 0ℓ 0ℓ
BeatTime n = TimeCat (BeatPoset n)

SubBeatPoset : ℕ → ℕ → Poset 0ℓ 0ℓ 0ℓ
SubBeatPoset n s = ×-poset ℕ.≤-poset (×-poset (Fin.≤-poset n) (Fin.≤-poset s))

SubBeatTime : ℕ → ℕ → Category 0ℓ 0ℓ 0ℓ
SubBeatTime n s = TimeCat (SubBeatPoset n s)
```
