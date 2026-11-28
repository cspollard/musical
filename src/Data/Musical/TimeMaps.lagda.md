# Changes of time

Time-scaling, delay and change of meter are **functors between time
categories**. A piece over the line of steps `LineTime` is independent of
any bar structure; each meter is a functor into the line, and
`precompose` along it says how a line piece is heard in that meter.

- `beatToLine n` and `subBeatToLine n s`: the meter functors (a bar of `n`
  beats, a beat of `s` steps).
- `scale k` (`i ↦ k * i`) and `shift d` (`i ↦ d + i`): slowing down by a
  whole factor and delaying.
- The laws (`scale-scale`, `shift-shift`, `scale-shift`) hold on objects
  on the nose; the categories are thin, so that is all there is to
  prove.
- Because `precompose` is functorial, reindexing along a composite is
  reindexing twice. Transposition commutes with all of this by
  `Data.Musical.Transpose.transpose-reindex`.

```agda
module Data.Musical.TimeMaps where

open import Level using (0ℓ)
open import Data.Nat using (ℕ; _+_; _*_; _≤_)
open import Data.Nat.Properties
  using (+-monoʳ-≤; *-monoʳ-≤; *-assoc; +-assoc; *-distribˡ-+; ≤-poset)
open import Relation.Binary using (Poset)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong)
open import Data.Fin using (Fin)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)

open import Data.Musical.Time

-- The line of steps: `ℕ` under `≤`.
LinePoset : Poset 0ℓ 0ℓ 0ℓ
LinePoset = ≤-poset

LineTime : Category 0ℓ 0ℓ 0ℓ
LineTime = TimeCat LinePoset

-- A monotone map of posets is a functor between their thin categories.
monoFunctor :
  ∀ {P Q : Poset 0ℓ 0ℓ 0ℓ} (f : Poset.Carrier P → Poset.Carrier Q) →
  (∀ {x y} → Poset._≤_ P x y → Poset._≤_ Q (f x) (f y)) →
  Functor (TimeCat P) (TimeCat Q)
monoFunctor f mono = record
  { F₀           = f
  ; F₁           = mono
  ; identity     = _
  ; homomorphism = _
  ; F-resp-≈     = _
  }

------------------------------------------------------------------------
-- Meters
------------------------------------------------------------------------

beatToLine : ∀ n → Functor (BeatTime n) LineTime
beatToLine n = monoFunctor {P = BeatPoset n} {Q = LinePoset} (beatIdx n) (beatIdx-mono n)

subBeatToLine : ∀ n s → Functor (SubBeatTime n s) LineTime
subBeatToLine n s = monoFunctor {P = SubBeatPoset n s} {Q = LinePoset} (subBeatIdx n s) (subBeatIdx-mono n s)

------------------------------------------------------------------------
-- Scaling and delay
------------------------------------------------------------------------

-- Slow down by the whole factor `k`.
scale : ℕ → Functor LineTime LineTime
scale k = monoFunctor {P = LinePoset} {Q = LinePoset} (k *_) (*-monoʳ-≤ k)

-- Delay by `d` steps.
shift : ℕ → Functor LineTime LineTime
shift d = monoFunctor {P = LinePoset} {Q = LinePoset} (d +_) (+-monoʳ-≤ d)

scale-scale : ∀ j k i → k * (j * i) ≡ (k * j) * i
scale-scale j k i = sym (*-assoc k j i)

shift-shift : ∀ d e i → e + (d + i) ≡ (e + d) + i
shift-shift d e i = sym (+-assoc e d i)

-- Scaling then delaying: `d + k * i`; scaling distributes over delay.
scale-shift : ∀ k d i → k * (d + i) ≡ k * d + k * i
scale-shift = *-distribˡ-+
```
