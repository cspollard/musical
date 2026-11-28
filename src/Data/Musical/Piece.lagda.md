# Musical Pieces

A `Piece` over an abstract time category `Time` and an abstract music
category `Music` is a functor `Time → Music`, i.e. an object of the
functor category `Pieces Time Music = [ Time , Music ]`. Morphisms of
pieces are natural transformations.

Structure is inherited from the two arguments, functorially:

- `postcompose F : Pieces T M₁ ⇒ Pieces T M₂` for a music functor
  `F : M₁ → M₂` (transposition, forgetting articulation, …);
- `precompose τ : Pieces T M ⇒ Pieces T′ M` for a time functor
  `τ : T′ → T` (time-scaling, meter embedding, restriction to a grid, …).

`mapMusic` and `reindexTime` are the object parts of these functors.

```agda
module Data.Musical.Piece where

open import Level using (Level; _⊔_)
open import Categories.Category using (Category)
open import Categories.Category.Construction.Functors using (Functors)
open import Categories.Functor using (Functor; _∘F_)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper; _∘ˡ_; _∘ʳ_)
open import Categories.NaturalTransformation.NaturalIsomorphism using (NaturalIsomorphism; niHelper)

private
  variable
    t₁ t₂ t₃ s₁ s₂ s₃ m₁ m₂ m₃ n₁ n₂ n₃ : Level

-- The category of pieces: functors Time → Music and natural
-- transformations.
Pieces : Category t₁ t₂ t₃ → Category m₁ m₂ m₃ → Category _ _ _
Pieces = Functors

Piece : Category t₁ t₂ t₃ → Category m₁ m₂ m₃ → Set (t₁ ⊔ t₂ ⊔ t₃ ⊔ m₁ ⊔ m₂ ⊔ m₃)
Piece Time Music = Functor Time Music

mapMusic :
  {Time : Category t₁ t₂ t₃}
  {Music₁ : Category m₁ m₂ m₃}
  {Music₂ : Category n₁ n₂ n₃} →
  Functor Music₁ Music₂ → Piece Time Music₁ → Piece Time Music₂
mapMusic F p = F ∘F p

reindexTime :
  {Time′ : Category s₁ s₂ s₃}
  {Time : Category t₁ t₂ t₃}
  {Music : Category m₁ m₂ m₃} →
  Functor Time′ Time → Piece Time Music → Piece Time′ Music
reindexTime τ p = p ∘F τ

------------------------------------------------------------------------
-- (Pre/post)composition as functors between functor categories
------------------------------------------------------------------------

postcompose :
  {Time : Category t₁ t₂ t₃}
  {Music₁ : Category m₁ m₂ m₃}
  {Music₂ : Category n₁ n₂ n₃} →
  Functor Music₁ Music₂ → Functor (Pieces Time Music₁) (Pieces Time Music₂)
postcompose {Music₂ = Music₂} F = record
  { F₀           = mapMusic F
  ; F₁           = λ α → F ∘ˡ α
  ; identity     = Functor.identity F
  ; homomorphism = Functor.homomorphism F
  ; F-resp-≈     = λ eq → Functor.F-resp-≈ F eq
  }

precompose :
  {Time′ : Category s₁ s₂ s₃}
  {Time : Category t₁ t₂ t₃}
  {Music : Category m₁ m₂ m₃} →
  Functor Time′ Time → Functor (Pieces Time Music) (Pieces Time′ Music)
precompose {Music = Music} τ = record
  { F₀           = reindexTime τ
  ; F₁           = λ α → α ∘ʳ τ
  ; identity     = Category.Equiv.refl Music
  ; homomorphism = Category.Equiv.refl Music
  ; F-resp-≈     = λ eq → eq
  }

------------------------------------------------------------------------
-- Post- and pre-composition commute
------------------------------------------------------------------------

-- Changing the music (e.g. transposing) and changing the time axis (e.g.
-- restricting to a finite grid) commute, naturally in the piece.
postcompose-precompose :
  {Time′ : Category s₁ s₂ s₃}
  {Time : Category t₁ t₂ t₃}
  {Music₁ : Category m₁ m₂ m₃}
  {Music₂ : Category n₁ n₂ n₃} →
  (F : Functor Music₁ Music₂) (τ : Functor Time′ Time) →
  NaturalIsomorphism
    (postcompose {Time = Time′} F ∘F precompose {Music = Music₁} τ)
    (precompose {Music = Music₂} τ ∘F postcompose {Time = Time} F)
postcompose-precompose {Time′ = Time′} {Music₂ = Music₂} F τ = niHelper record
  { η       = λ X → ntHelper {F = F ∘F (X ∘F τ)} {G = (F ∘F X) ∘F τ}
      (record { η = λ _ → Category.id Music₂ ; commute = λ _ → Category.Equiv.trans Music₂ (Category.identityˡ Music₂)
                          (Category.Equiv.sym Music₂ (Category.identityʳ Music₂)) })
  ; η⁻¹     = λ X → ntHelper {F = (F ∘F X) ∘F τ} {G = F ∘F (X ∘F τ)}
      (record { η = λ _ → Category.id Music₂ ; commute = λ _ → Category.Equiv.trans Music₂ (Category.identityˡ Music₂)
                          (Category.Equiv.sym Music₂ (Category.identityʳ Music₂)) })
  ; commute = λ _ → Category.Equiv.trans Music₂ (Category.identityˡ Music₂)
                      (Category.Equiv.sym Music₂ (Category.identityʳ Music₂))
  ; iso     = λ _ → record
      { isoˡ = Category.identity² Music₂
      ; isoʳ = Category.identity² Music₂
      }
  }
```
