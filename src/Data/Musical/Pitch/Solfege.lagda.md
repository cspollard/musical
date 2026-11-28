# Solfege Notes

Diatonic solfege syllables (`Do`, `Re`, `Mi`, `Fa`, `Sol`, `La`, `Ti`),
together with their equivalence relation (propositional equality), decidable equality, and `Setoid`
structure. Note that `Do` is capitalized because `do` is a reserved keyword
in Agda.

```agda
module Data.Musical.Pitch.Solfege where

open import Level using (0ℓ)
open import Relation.Binary using (Rel; Setoid; IsEquivalence; Decidable)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)

data Solfege : Set where
  Do Re Mi Fa Sol La Ti : Solfege

-- Solfege is a discrete set: its equivalence is propositional equality.
_≈_ : Rel Solfege 0ℓ
_≈_ = _≡_

refl : {x : Solfege} → x ≈ x
refl = ≡.refl

sym : {x y : Solfege} → x ≈ y → y ≈ x
sym = ≡.sym

trans : {x y z : Solfege} → x ≈ y → y ≈ z → x ≈ z
trans = ≡.trans

isEquivalence : IsEquivalence _≈_
isEquivalence = ≡.isEquivalence

setoid : Setoid 0ℓ 0ℓ
setoid = ≡.setoid Solfege

_≟_ : Decidable _≈_
Do  ≟ Do  = yes ≡.refl
Re  ≟ Re  = yes ≡.refl
Mi  ≟ Mi  = yes ≡.refl
Fa  ≟ Fa  = yes ≡.refl
Sol ≟ Sol = yes ≡.refl
La  ≟ La  = yes ≡.refl
Ti  ≟ Ti  = yes ≡.refl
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
