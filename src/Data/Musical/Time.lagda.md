# Musical Time

Time is modeled as a `Poset`, turned into a thin category via
`Categories.Category.Construction.Thin`. As a concrete example,
`BeatPoset n` pairs a measure number (`ℕ`) with a beat index (`Fin n`)
under the lexicographic order `×-poset`.

```agda
module Data.Musical.Time where

open import Level using (Level; 0ℓ)
open import Data.Nat using (ℕ; suc; _+_; _*_; _≤_; _<_)
open import Data.Nat.Properties as ℕ using ()
open import Data.Nat.Properties
  using (+-monoʳ-≤; +-monoʳ-<; +-comm; *-monoˡ-≤; m≤m+n; <⇒≤; ≤∧≢⇒<; module ≤-Reasoning)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties as Fin using (toℕ<n)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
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
```

## Linear index for sub-beat grids

A sub-beat time `(m , (b , t))` (measure, beat, step within the beat) sits
at `m * (n * s) + (b * s + t)`. Both this and `beatIdx` are instances of
one fact: a lexicographic pair `(m , a)` with `a < N` indexes at
`m * N + a` monotonically.

```agda
lexIdx-mono :
  ∀ N {m m′ a a′} → a < N →
  (m < m′ ⊎ (m ≡ m′ × a ≤ a′)) → m * N + a ≤ m′ * N + a′
lexIdx-mono N {m} {.m} {a} {a′} a<N (inj₂ (refl , a≤a′)) =
  +-monoʳ-≤ (m * N) a≤a′
lexIdx-mono N {m} {m′} {a} {a′} a<N (inj₁ m<m′) =
  begin
    m * N + a    ≤⟨ +-monoʳ-≤ (m * N) (<⇒≤ a<N) ⟩
    m * N + N    ≡⟨ +-comm (m * N) N ⟩
    N + m * N    ≡⟨⟩
    suc m * N    ≤⟨ *-monoˡ-≤ N m<m′ ⟩
    m′ * N       ≤⟨ m≤m+n (m′ * N) a′ ⟩
    m′ * N + a′  ∎
  where open ≤-Reasoning

subBeatIdx : ∀ n s → ℕ × (Fin n × Fin s) → ℕ
subBeatIdx n s (m , (b , t)) = m * (n * s) + (toℕ b * s + toℕ t)

private
  inner< : ∀ n s (b : Fin n) (t : Fin s) → toℕ b * s + toℕ t < n * s
  inner< n s b t =
    begin-strict
      toℕ b * s + toℕ t  <⟨ +-monoʳ-< (toℕ b * s) (toℕ<n t) ⟩
      toℕ b * s + s      ≡⟨ +-comm (toℕ b * s) s ⟩
      s + toℕ b * s      ≡⟨⟩
      suc (toℕ b) * s    ≤⟨ *-monoˡ-≤ s (toℕ<n b) ⟩
      n * s              ∎
    where open ≤-Reasoning

subBeatIdx-mono :
  ∀ n s {x y : ℕ × (Fin n × Fin s)} →
  Poset._≤_ (SubBeatPoset n s) x y → subBeatIdx n s x ≤ subBeatIdx n s y
subBeatIdx-mono n s {m , (b , t)} {m′ , (b′ , t′)} le =
  lexIdx-mono (n * s) {m} {m′} (inner< n s b t) (step le)
  where
    inner :
      Poset._≤_ (×-poset (Fin.≤-poset n) (Fin.≤-poset s)) (b , t) (b′ , t′) →
      toℕ b * s + toℕ t ≤ toℕ b′ * s + toℕ t′
    inner (inj₁ (b≤b′ , b≢b′)) =
      lexIdx-mono s {toℕ b} {toℕ b′} {toℕ t} {toℕ t′} (toℕ<n t)
        (inj₁ (≤∧≢⇒< b≤b′ (λ e → b≢b′ (Fin.toℕ-injective e))))
    inner (inj₂ (refl , t≤t′)) =
      lexIdx-mono s {toℕ b} {toℕ b} {toℕ t} {toℕ t′} (toℕ<n t) (inj₂ (refl , t≤t′))

    step : Poset._≤_ (SubBeatPoset n s) (m , (b , t)) (m′ , (b′ , t′)) →
           m < m′ ⊎ (m ≡ m′ × toℕ b * s + toℕ t ≤ toℕ b′ * s + toℕ t′)
    step (inj₁ (m≤m′ , m≢m′)) = inj₁ (≤∧≢⇒< m≤m′ m≢m′)
    step (inj₂ (refl , i))    = inj₂ (refl , inner i)
```
