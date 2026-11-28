# Stretching keeps one note

`onset p` is a functor out of the line of steps: silence at step `0`, then
the note `p` is begun at step `1` and held ever after.

Stretching is precomposition with `⌊·/k⌋`. Because functors preserve
identities, a step that the time map collapses (`⌊i/k⌋ = ⌊(i+1)/k⌋`) is the
identity, i.e. a hold: the stretched piece has one onset and then holds,
instead of re-striking the note each step as `Evolution` does.

```agda
open import Level using (0ℓ)
open import Relation.Binary using (Setoid)

module Data.Musical.Articulation.Stretch
  (S : Setoid 0ℓ 0ℓ) (p : Setoid.Carrier S) where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _≤_; _/_)
open import Data.Nat.DivMod using (/-monoˡ-≤)
open import Data.Nat.Properties using (≤-trans; n≤1+n)
open import Categories.Functor using (Functor; _∘F_)

open import Data.Musical.TimeMaps using (LineTime; monoFunctor; LinePoset)
open import Data.Musical.Articulation S

onset₀ : ℕ → Maybe (Setoid.Carrier S)
onset₀ zero    = nothing
onset₀ (suc _) = just p

-- Matches on the indices, not the order proof, so it computes on literals.
onset₁ : ∀ {i j : ℕ} → i ≤ j → Hom (onset₀ i) (onset₀ j)
onset₁ {zero}  {zero}  _ = hrest
onset₁ {zero}  {suc j} _ = hbegin
onset₁ {suc i} {suc j} _ = hold (Setoid.refl S)
onset₁ {suc i} {zero}  ()

onset-id : ∀ {i} (q : i ≤ i) → onset₁ q ≐ idH (onset₀ i)
onset-id {zero}  _ = ≐rest
onset-id {suc i} _ = ≐hold

onset-resp : ∀ {i j} (f g : i ≤ j) → onset₁ f ≐ onset₁ g
onset-resp {zero}  {zero}  _ _ = ≐rest
onset-resp {zero}  {suc j} _ _ = ≐begin
onset-resp {suc i} {suc j} _ _ = ≐hold
onset-resp {suc i} {zero}  () _

onset-∘ : ∀ {i j k} (f : i ≤ j) (g : j ≤ k) →
          onset₁ (≤-trans f g) ≐ onset₁ g ∘H onset₁ f
onset-∘ {zero}  {zero}  {zero}  _ _ = ≐rest
onset-∘ {zero}  {zero}  {suc k} _ _ = ≐begin
onset-∘ {zero}  {suc j} {suc k} _ _ = ≐begin
onset-∘ {suc i} {suc j} {suc k} _ _ = ≐hold
onset-∘ {zero}  {suc j} {zero}  _ ()
onset-∘ {suc i} {zero}  {k}     () _
onset-∘ {suc i} {suc j} {zero}  _ ()

-- Silence, then the note `p` from step 1 on.
onset : Functor LineTime Art
onset = record
  { F₀           = onset₀
  ; F₁           = onset₁
  ; identity     = onset-id _
  ; homomorphism = onset-∘ _ _
  ; F-resp-≈     = λ {_} {_} {f} {g} _ → onset-resp f g
  }

-- Stretch by 2: precompose with `⌊i/2⌋`.
decimate2 : Functor LineTime LineTime
decimate2 = monoFunctor {P = LinePoset} {Q = LinePoset} (λ i → i / 2) (/-monoˡ-≤ 2)

stretched : Functor LineTime Art
stretched = onset ∘F decimate2

-- Step i → i+1 of the stretched piece, read off as a morphism.
stretchStep : ∀ (i : ℕ) → Hom (Functor.F₀ stretched i) (Functor.F₀ stretched (suc i))
stretchStep i = Functor.F₁ stretched (n≤1+n i)

-- The stretched note begins once, at step 2, and is then held; no step
-- re-strikes it.
stretch-0 : stretchStep 0 ≐ hrest
stretch-0 = ≐rest

stretch-1 : stretchStep 1 ≐ hbegin
stretch-1 = ≐begin

stretch-2 : stretchStep 2 ≐ hold (Setoid.refl S)
stretch-2 = ≐hold

stretch-3 : stretchStep 3 ≐ hold (Setoid.refl S)
stretch-3 = ≐hold
```
