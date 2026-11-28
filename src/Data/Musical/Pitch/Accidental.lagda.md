# Accidentals

Parametric representation of musical accidentals (`natural`, `flat`, `sharp`)
over an arbitrary note type `A`, together with its induced `Setoid` structure.

```agda
module Data.Musical.Pitch.Accidental where

open import Level using (Level; Lift; lift; lower)
open import Data.Empty using (⊥)
open import Relation.Binary using (Rel; Setoid; IsEquivalence; Decidable)
open import Relation.Nullary using (yes; no)

private
  variable
    ℓ ℓ′ c r : Level
    A : Set ℓ
    B : Set ℓ′

data Accidental (A : Set ℓ) : Set ℓ where
  natural : A → Accidental A
  flat    : A → Accidental A
  sharp   : A → Accidental A

map : (A → B) → Accidental A → Accidental B
map f (natural x) = natural (f x)
map f (flat    x) = flat    (f x)
map f (sharp   x) = sharp   (f x)

extract : Accidental A → A
extract (natural x) = x
extract (flat    x) = x
extract (sharp   x) = x

_≈_ : {A : Set c} → Rel A r → Rel (Accidental A) r
_≈_ _≈A_ (natural x) (natural y) = x ≈A y
_≈_ _≈A_ (flat    x) (flat    y) = x ≈A y
_≈_ _≈A_ (sharp   x) (sharp   y) = x ≈A y
_≈_ _≈A_ _           _           = Lift _ ⊥

module _ (S : Setoid c r) where
  open Setoid S using () renaming (Carrier to C; _≈_ to _≈C_; refl to reflC; sym to symC; trans to transC)

  ≈-refl : {x : Accidental C} → _≈_ _≈C_ x x
  ≈-refl {natural _} = reflC
  ≈-refl {flat    _} = reflC
  ≈-refl {sharp   _} = reflC

  ≈-sym : {x y : Accidental C} → _≈_ _≈C_ x y → _≈_ _≈C_ y x
  ≈-sym {natural _} {natural _} eq = symC eq
  ≈-sym {flat    _} {flat    _} eq = symC eq
  ≈-sym {sharp   _} {sharp   _} eq = symC eq

  ≈-trans : {x y z : Accidental C} → _≈_ _≈C_ x y → _≈_ _≈C_ y z → _≈_ _≈C_ x z
  ≈-trans {natural _} {natural _} {natural _} eq₁ eq₂ = transC eq₁ eq₂
  ≈-trans {flat    _} {flat    _} {flat    _} eq₁ eq₂ = transC eq₁ eq₂
  ≈-trans {sharp   _} {sharp   _} {sharp   _} eq₁ eq₂ = transC eq₁ eq₂

  isEquivalence : IsEquivalence (_≈_ _≈C_)
  isEquivalence = record
    { refl  = λ {x} → ≈-refl {x}
    ; sym   = λ {x} {y} → ≈-sym {x} {y}
    ; trans = λ {x} {y} {z} → ≈-trans {x} {y} {z}
    }

  setoid : Setoid c r
  setoid = record
    { Carrier       = Accidental C
    ; _≈_           = _≈_ _≈C_
    ; isEquivalence = isEquivalence
    }

-- Decidability lifts from the underlying note type.
dec : {A : Set c} {_≈A_ : Rel A r} → Decidable _≈A_ → Decidable (_≈_ _≈A_)
dec _≟_ (natural x) (natural y) = x ≟ y
dec _≟_ (flat    x) (flat    y) = x ≟ y
dec _≟_ (sharp   x) (sharp   y) = x ≟ y
dec _≟_ (natural _) (flat    _) = no lower
dec _≟_ (natural _) (sharp   _) = no lower
dec _≟_ (flat    _) (natural _) = no lower
dec _≟_ (flat    _) (sharp   _) = no lower
dec _≟_ (sharp   _) (natural _) = no lower
dec _≟_ (sharp   _) (flat    _) = no lower
```
