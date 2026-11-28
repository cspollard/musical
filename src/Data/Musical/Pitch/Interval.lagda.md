# Pitch Intervals

This module defines:
- `ℤ-Cat`: the integers `ℤ` as a category whose morphisms `m ⇒ n` are
  signed differences `Δ : ℤ` with `m + Δ ≡ n`, identity `0`, and
  composition given by integer addition.
- `Pitch-Cat`: the discrete category on `Pitch.setoid` via
  `Categories.Category.Construction.SetoidDiscrete`.
- `pitchToℤ-Functor`: a functor `Pitch-Cat → ℤ-Cat` parameterized
  by a choice of `zero : Pitch`.
- `PitchInterval`: the category of pitches and chromatic intervals,
  obtained by pulling back `ℤ-Cat` along `pitchToℤ-Functor` via
  `Categories.Category.SubCategory.FullSubCategory`.

```agda
module Data.Musical.Pitch.Interval where

open import Level using (0ℓ; lift)
open import Data.Product using (_,_)
open import Data.Integer using (ℤ; +_; _+_; _-_; _*_)
open import Data.Integer.Properties using (+-assoc; +-identityˡ; +-identityʳ)
open import Relation.Binary using (Setoid)
open import Relation.Binary.PropositionalEquality as ≡
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Categories.Category using (Category)
open import Categories.Category.Discrete using (DiscreteCategory)
open import Categories.Category.Construction.SetoidDiscrete using (Discrete)
open import Categories.Functor using (Functor)
open import Categories.Category.SubCategory using (FullSubCategory)

open import Data.Musical.Pitch as Pitch using (Pitch)
open import Data.Musical.Pitch.Solfege as Solfege
  using (Solfege; Do; Re; Mi; Fa; Sol; La; Ti; do≈; re≈; mi≈; fa≈; sol≈; la≈; ti≈)
open import Data.Musical.Pitch.Octave as Octave using (octave)
open import Data.Musical.Pitch.Accidental as Accidental
  using (Accidental; natural; flat; sharp)

record Diff (m n : ℤ) : Set where
  constructor diff
  field
    Δ     : ℤ
    proof : m + Δ ≡ n

open Diff public

ℤ-Cat : Category 0ℓ 0ℓ 0ℓ
ℤ-Cat = record
  { Obj       = ℤ
  ; _⇒_       = Diff
  ; _≈_       = λ f g → Δ f ≡ Δ g
  ; id        = λ {m} → diff (+ 0) (+-identityʳ m)
  ; _∘_       = λ {m} {n} {p} (diff d₂ p₂) (diff d₁ p₁) →
      diff (d₁ + d₂)
           (trans (sym (+-assoc m d₁ d₂))
                  (trans (cong (_+ d₂) p₁) p₂))
  ; assoc     = λ {a} {b} {c} {d} {f} {g} {h} → sym (+-assoc (Δ f) (Δ g) (Δ h))
  ; sym-assoc = λ {a} {b} {c} {d} {f} {g} {h} → +-assoc (Δ f) (Δ g) (Δ h)
  ; identityˡ = λ {a} {b} {f} → +-identityʳ (Δ f)
  ; identityʳ = λ {a} {b} {f} → +-identityˡ (Δ f)
  ; identity² = refl
  ; equiv     = record
      { refl  = refl
      ; sym   = sym
      ; trans = trans
      }
  ; ∘-resp-≈  = λ {a} {b} {c} {f} {h} {g} {i} eq₁ eq₂ → cong₂ _+_ eq₂ eq₁
  }

Pitch-Cat : Category 0ℓ 0ℓ 0ℓ
Pitch-Cat = DiscreteCategory.category (Discrete {e = 0ℓ} Pitch.setoid)

solfegeSemitones : Solfege → ℤ
solfegeSemitones Do  = + 0
solfegeSemitones Re  = + 2
solfegeSemitones Mi  = + 4
solfegeSemitones Fa  = + 5
solfegeSemitones Sol = + 7
solfegeSemitones La  = + 9
solfegeSemitones Ti  = + 11

solfegeSemitones-cong : ∀ {x y} → x Solfege.≈ y → solfegeSemitones x ≡ solfegeSemitones y
solfegeSemitones-cong do≈  = refl
solfegeSemitones-cong re≈  = refl
solfegeSemitones-cong mi≈  = refl
solfegeSemitones-cong fa≈  = refl
solfegeSemitones-cong sol≈ = refl
solfegeSemitones-cong la≈  = refl
solfegeSemitones-cong ti≈  = refl

accidentalNoteSemitones : Accidental Solfege → ℤ
accidentalNoteSemitones (natural s) = solfegeSemitones s
accidentalNoteSemitones (flat    s) = solfegeSemitones s - (+ 1)
accidentalNoteSemitones (sharp   s) = solfegeSemitones s + (+ 1)

accidentalNoteSemitones-cong :
  ∀ {x y} → Setoid._≈_ (Accidental.setoid Solfege.setoid) x y →
  accidentalNoteSemitones x ≡ accidentalNoteSemitones y
accidentalNoteSemitones-cong {natural _} {natural _} eq =
  solfegeSemitones-cong eq
accidentalNoteSemitones-cong {flat _} {flat _} eq =
  cong (_- (+ 1)) (solfegeSemitones-cong eq)
accidentalNoteSemitones-cong {sharp _} {sharp _} eq =
  cong (_+ (+ 1)) (solfegeSemitones-cong eq)

semitones : Pitch → ℤ
semitones (octave n a) = (+ 12) * n + accidentalNoteSemitones a

semitones-cong : ∀ {p q} → p Pitch.≈ q → semitones p ≡ semitones q
semitones-cong {octave n₁ a₁} {octave n₂ a₂} (lift n≡ , a≈) =
  cong₂ _+_
    (cong ((+ 12) *_) n≡)
    (accidentalNoteSemitones-cong {a₁} {a₂} a≈)

pitchToℤ : (zero : Pitch) → Pitch → ℤ
pitchToℤ zero p = semitones p - semitones zero

pitchToℤ-Functor : (zero : Pitch) → Functor Pitch-Cat ℤ-Cat
pitchToℤ-Functor zero = record
  { F₀           = pitchToℤ zero
  ; F₁           = λ {A} {B} eq →
      diff (+ 0) (trans (+-identityʳ _) (cong (_- semitones zero) (semitones-cong {A} {B} eq)))
  ; identity     = refl
  ; homomorphism = refl
  ; F-resp-≈     = λ _ → refl
  }

PitchInterval : (zero : Pitch) → Category 0ℓ 0ℓ 0ℓ
PitchInterval zero = FullSubCategory ℤ-Cat (Functor.F₀ (pitchToℤ-Functor zero))

pitchIntervalToℤ : (zero : Pitch) → Functor (PitchInterval zero) ℤ-Cat
pitchIntervalToℤ zero = record
  { F₀           = pitchToℤ zero
  ; F₁           = λ f → f
  ; identity     = refl
  ; homomorphism = refl
  ; F-resp-≈     = λ eq → eq
  }
```
