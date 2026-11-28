# Stretching is adjoint to decimating

On the line of steps, slowing down by a whole factor `k > 0` has a right
adjoint, decimation by `k`:

```text
scale k ⊣ decimate k       k * x ≤ y  ⇔  x ≤ ⌊y / k⌋
```

Both are functors of the thin category `LineTime` (`Data.Musical.TimeMaps`),
so the whole content of the adjunction is the unit `x ≤ ⌊k·x / k⌋` (an
equality in fact) and the counit `k · ⌊y / k⌋ ≤ y`; naturality and the
triangle identities hold because the category is thin.

Reindexing along a functor is precomposition, which reverses direction
(`Data.Musical.Piece.precompose`), so on pieces the adjunction reads
*stretch ⊣ decimate* the other way round: the left adjoint of reindexing
along `scale k` is reindexing along `decimate k`. A *stretched* piece is
`P ∘ decimate k`, which is exactly the construction in
`Data.Musical.Articulation.Stretch`.

Delay goes the other way: `shift d` is the *right* adjoint, with left
adjoint `advance d` (`x ↦ x ∸ d`): `x ∸ d ≤ y ⇔ x ≤ d + y`. (There is no
adjunction `shift d ⊣ (· ∸ d)`: `d + x ≤ y ⇔ x ≤ y ∸ d` fails when `y < d`,
as `x = 0` shows. An earlier note in this project had it backwards.)

```agda
module Data.Musical.TimeAdjunction where

open import Level using (0ℓ)
open import Data.Nat using (ℕ; NonZero; _∸_; _/_)
open import Data.Nat.DivMod using (/-monoˡ-≤; m*n/n≡m; m/n*n≤m)
open import Data.Nat.Properties
  using (≤-reflexive; *-comm; ≤-trans; m+n∸m≡n; m≤n+m∸n; ∸-monoˡ-≤)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans)

open import Categories.Adjoint using (Adjoint)
open import Categories.Functor using (Functor; _∘F_) renaming (id to idF)
open import Categories.NaturalTransformation using (ntHelper)

open import Data.Musical.TimeMaps

-- Decimation: `⌊i / k⌋`.
decimate : (k : ℕ) {{_ : NonZero k}} → Functor LineTime LineTime
decimate k = monoFunctor {P = LinePoset} {Q = LinePoset} (λ i → i / k) (/-monoˡ-≤ k)

scale⊣decimate : (k : ℕ) {{_ : NonZero k}} → Adjoint (scale k) (decimate k)
scale⊣decimate k = record
  { unit   = ntHelper record
      { η       = λ x → ≤-reflexive (sym (trans (cong (_/ k) (*-comm k x)) (m*n/n≡m x k)))
      ; commute = λ _ → _
      }
  ; counit = ntHelper record
      { η       = λ y → ≤-trans (≤-reflexive (*-comm k (y / k))) (m/n*n≤m y k)
      ; commute = λ _ → _
      }
  ; zig = _
  ; zag = _
  }

-- Advance: `x ∸ d`, the left adjoint of delay.
advance : ℕ → Functor LineTime LineTime
advance d = monoFunctor {P = LinePoset} {Q = LinePoset} (_∸ d) (∸-monoˡ-≤ d)

advance⊣shift : (d : ℕ) → Adjoint (advance d) (shift d)
advance⊣shift d = record
  { unit   = ntHelper record
      { η       = λ x → m≤n+m∸n x d
      ; commute = λ _ → _
      }
  ; counit = ntHelper record
      { η       = λ y → ≤-reflexive (m+n∸m≡n d y)
      ; commute = λ _ → _
      }
  ; zig = _
  ; zag = _
  }
```
