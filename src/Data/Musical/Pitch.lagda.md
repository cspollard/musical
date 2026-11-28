# Pitch

A `Pitch` is represented directly as `Octave (Accidental Solfege)`,
composing the `Setoid` functors `Octave` and `Accidental` over `Solfege`.

```agda
module Data.Musical.Pitch where

open import Level using (0ℓ)
open import Data.Integer using (ℤ)
open import Relation.Binary using (Rel; Setoid)

open import Data.Musical.Pitch.Solfege as Solfege using (Solfege)
open import Data.Musical.Pitch.Octave as Octave using (Octave; octave; number; note)
open import Data.Musical.Pitch.Accidental as Accidental using (Accidental; extract)

Pitch : Set
Pitch = Octave (Accidental Solfege)

setoid : Setoid 0ℓ 0ℓ
setoid = Octave.setoid (Accidental.setoid Solfege.setoid)

_≈_ : Rel Pitch 0ℓ
_≈_ = Setoid._≈_ setoid

solfege : Pitch → Solfege
solfege p = extract (note p)

octaveNumber : Pitch → ℤ
octaveNumber = number

pitch : Solfege → ℤ → (∀ {A : Set} → A → Accidental A) → Pitch
pitch s n acc = octave n (acc s)
```
