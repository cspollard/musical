# Musical Pieces

A `Piece` over an abstract time category `Time` and an abstract music
category `Music` is a functor `Time → Music`. Keeping both categories
abstract lets us define general transformations such as post-composing
with a music functor (`mapMusic`, e.g. transposition) and pre-composing
with a time reindexing functor (`reindexTime`, e.g. time-scaling or meter
embedding).

```agda
module Data.Musical.Piece where

open import Level using (Level; _⊔_)
open import Categories.Category using (Category)
open import Categories.Functor using (Functor; _∘F_)

private
  variable
    t₁ t₂ t₃ s₁ s₂ s₃ m₁ m₂ m₃ n₁ n₂ n₃ : Level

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
```
