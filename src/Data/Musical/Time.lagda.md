# Musical Time

Time is modeled as a `Poset`, turned into a thin category via
`Categories.Category.Construction.Thin`. As a concrete example,
`BeatPoset n` pairs a measure number (`ℕ`) with a beat index (`Fin n`)
under the lexicographic order `×-poset`.

```agda
module Data.Musical.Time where

open import Level using (Level; 0ℓ)
open import Data.Nat using (ℕ; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties as ℕ using ()
open import Data.Nat.Properties
  using (+-monoʳ-≤; +-comm; *-monoˡ-≤; m≤m+n; <⇒≤; ≤∧≢⇒<; module ≤-Reasoning)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties as Fin using (toℕ<n)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)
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

## Linear index

A beat time `(m , j)` (measure `m`, beat `j`) sits at position `m * n + j`
on the line of beats. The index is monotone, which is what lets a stream
indexed by `ℕ` define a functor out of `BeatTime n`.

```agda
beatIdx : ∀ n → ℕ × Fin n → ℕ
beatIdx n (m , j) = m * n + toℕ j

beatIdx-mono :
  ∀ n {x y : ℕ × Fin n} →
  Poset._≤_ (BeatPoset n) x y → beatIdx n x ≤ beatIdx n y
beatIdx-mono n {m , j} {m′ , j′} (inj₂ (refl , j≤j′)) = +-monoʳ-≤ (m * n) j≤j′
beatIdx-mono n {m , j} {m′ , j′} (inj₁ (m≤m′ , m≢m′)) =
  begin
    m * n + toℕ j  ≤⟨ +-monoʳ-≤ (m * n) (<⇒≤ (toℕ<n j)) ⟩
    m * n + n      ≡⟨ +-comm (m * n) n ⟩
    n + m * n      ≡⟨⟩
    suc m * n      ≤⟨ *-monoˡ-≤ n (≤∧≢⇒< m≤m′ m≢m′) ⟩
    m′ * n         ≤⟨ m≤m+n (m′ * n) (toℕ j′) ⟩
    m′ * n + toℕ j′ ∎
  where open ≤-Reasoning
