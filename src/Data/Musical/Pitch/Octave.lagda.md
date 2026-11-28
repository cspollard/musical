# Octaves

Parametric representation of an octave assignment (`number : ℤ`)
for an arbitrary note type `A`, together with its induced `Setoid` structure.

```agda
module Data.Musical.Pitch.Octave where

open import Level using (Level; Lift; lift; lower; _⊔_)
open import Data.Integer using (ℤ; _≟_)
open import Relation.Nullary.Decidable using (map′; _×-dec_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary using (Rel; Setoid; IsEquivalence; Decidable)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)

private
  variable
    ℓ ℓ′ c r : Level
    A : Set ℓ
    B : Set ℓ′

record Octave (A : Set ℓ) : Set ℓ where
  constructor octave
  field
    number : ℤ
    note   : A

open Octave public

map : (A → B) → Octave A → Octave B
map f (octave n x) = octave n (f x)

_≈_ : {A : Set c} → Rel A r → Rel (Octave A) r
_≈_ {r = r} _≈A_ (octave n x) (octave m y) = Lift r (n ≡ m) × (x ≈A y)

module _ (S : Setoid c r) where
  open Setoid S using () renaming (Carrier to C; _≈_ to _≈C_; refl to reflC; sym to symC; trans to transC)

  ≈-refl : {x : Octave C} → _≈_ _≈C_ x x
  ≈-refl = lift ≡.refl , reflC

  ≈-sym : {x y : Octave C} → _≈_ _≈C_ x y → _≈_ _≈C_ y x
  ≈-sym (lift eq , eqA) = lift (≡.sym eq) , symC eqA

  ≈-trans : {x y z : Octave C} → _≈_ _≈C_ x y → _≈_ _≈C_ y z → _≈_ _≈C_ x z
  ≈-trans (lift eq₁ , eqA₁) (lift eq₂ , eqA₂) = lift (≡.trans eq₁ eq₂) , transC eqA₁ eqA₂

  isEquivalence : IsEquivalence (_≈_ _≈C_)
  isEquivalence = record
    { refl  = λ {x} → ≈-refl {x}
    ; sym   = λ {x} {y} → ≈-sym {x} {y}
    ; trans = λ {x} {y} {z} → ≈-trans {x} {y} {z}
    }

  setoid : Setoid c r
  setoid = record
    { Carrier       = Octave C
    ; _≈_           = _≈_ _≈C_
    ; isEquivalence = isEquivalence
    }

-- Decidability lifts from the underlying note type.
dec : {A : Set c} {_≈A_ : Rel A r} → Decidable _≈A_ → Decidable (_≈_ _≈A_)
dec _≈?_ (octave n x) (octave m y) = map′ (λ (p , q) → p , q) (λ x → x) (map′ lift lower (n ≟ m) ×-dec (x ≈? y))
```
