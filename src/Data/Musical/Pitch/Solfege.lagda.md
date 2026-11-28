# Solfege Notes

Diatonic solfege syllables (`Do`, `Re`, `Mi`, `Fa`, `Sol`, `La`, `Ti`),
together with their equivalence relation, decidable equality, and `Setoid`
structure. Note that `Do` is capitalized because `do` is a reserved keyword
in Agda.

```agda
module Data.Musical.Pitch.Solfege where

open import Level using (0ℓ)
open import Relation.Binary using (Rel; Setoid; IsEquivalence; Decidable)
open import Relation.Nullary using (Dec; yes; no)

data Solfege : Set where
  Do Re Mi Fa Sol La Ti : Solfege

data _≈_ : Rel Solfege 0ℓ where
  do≈  : Do  ≈ Do
  re≈  : Re  ≈ Re
  mi≈  : Mi  ≈ Mi
  fa≈  : Fa  ≈ Fa
  sol≈ : Sol ≈ Sol
  la≈  : La  ≈ La
  ti≈  : Ti  ≈ Ti

refl : {x : Solfege} → x ≈ x
refl {Do}  = do≈
refl {Re}  = re≈
refl {Mi}  = mi≈
refl {Fa}  = fa≈
refl {Sol} = sol≈
refl {La}  = la≈
refl {Ti}  = ti≈

sym : {x y : Solfege} → x ≈ y → y ≈ x
sym do≈  = do≈
sym re≈  = re≈
sym mi≈  = mi≈
sym fa≈  = fa≈
sym sol≈ = sol≈
sym la≈  = la≈
sym ti≈  = ti≈

trans : {x y z : Solfege} → x ≈ y → y ≈ z → x ≈ z
trans do≈  do≈  = do≈
trans re≈  re≈  = re≈
trans mi≈  mi≈  = mi≈
trans fa≈  fa≈  = fa≈
trans sol≈ sol≈ = sol≈
trans la≈  la≈  = la≈
trans ti≈  ti≈  = ti≈

isEquivalence : IsEquivalence _≈_
isEquivalence = record
  { refl  = refl
  ; sym   = sym
  ; trans = trans
  }

setoid : Setoid 0ℓ 0ℓ
setoid = record
  { Carrier       = Solfege
  ; _≈_           = _≈_
  ; isEquivalence = isEquivalence
  }

_≟_ : Decidable _≈_
Do  ≟ Do  = yes do≈
Re  ≟ Re  = yes re≈
Mi  ≟ Mi  = yes mi≈
Fa  ≟ Fa  = yes fa≈
Sol ≟ Sol = yes sol≈
La  ≟ La  = yes la≈
Ti  ≟ Ti  = yes ti≈
Do  ≟ Re  = no λ ()
Do  ≟ Mi  = no λ ()
Do  ≟ Fa  = no λ ()
Do  ≟ Sol = no λ ()
Do  ≟ La  = no λ ()
Do  ≟ Ti  = no λ ()
Re  ≟ Do  = no λ ()
Re  ≟ Mi  = no λ ()
Re  ≟ Fa  = no λ ()
Re  ≟ Sol = no λ ()
Re  ≟ La  = no λ ()
Re  ≟ Ti  = no λ ()
Mi  ≟ Do  = no λ ()
Mi  ≟ Re  = no λ ()
Mi  ≟ Fa  = no λ ()
Mi  ≟ Sol = no λ ()
Mi  ≟ La  = no λ ()
Mi  ≟ Ti  = no λ ()
Fa  ≟ Do  = no λ ()
Fa  ≟ Re  = no λ ()
Fa  ≟ Mi  = no λ ()
Fa  ≟ Sol = no λ ()
Fa  ≟ La  = no λ ()
Fa  ≟ Ti  = no λ ()
Sol ≟ Do  = no λ ()
Sol ≟ Re  = no λ ()
Sol ≟ Mi  = no λ ()
Sol ≟ Fa  = no λ ()
Sol ≟ La  = no λ ()
Sol ≟ Ti  = no λ ()
La  ≟ Do  = no λ ()
La  ≟ Re  = no λ ()
La  ≟ Mi  = no λ ()
La  ≟ Fa  = no λ ()
La  ≟ Sol = no λ ()
La  ≟ Ti  = no λ ()
Ti  ≟ Do  = no λ ()
Ti  ≟ Re  = no λ ()
Ti  ≟ Mi  = no λ ()
Ti  ≟ Fa  = no λ ()
Ti  ≟ Sol = no λ ()
Ti  ≟ La  = no λ ()
```
