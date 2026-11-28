# Musical States (Pitches and Rests)

This module defines `MaybePitchInterval`, a category whose objects are
`Maybe Pitch` (`just p` for a sounding pitch, `nothing` for a rest).
Between two sounding pitches `just p` and `just q`, morphisms are
`PitchInterval` differences; transitions involving rests (`nothing`) are
uniquely inhabited.

It also provides `fromPosetMap`, which lifts any function out of a
`Poset`'s carrier into a `Piece (TimeCat P) (MaybePitchInterval zero)`.

```agda
module Data.Musical.Music where

open import Level using (0ℓ)
open import Data.Unit using (⊤; tt)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Integer using (ℤ; +_; -_; _+_; _-_)
open import Data.Integer.Properties using (+-assoc; +-comm; +-identityˡ; +-identityʳ; +-inverseˡ; +-inverseʳ)
open import Relation.Binary using (Poset)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; refl; sym; trans; cong)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Pitch.Interval using (Diff; diff; Δ; pitchToℤ)
open import Data.Musical.Time using (TimeCat)
open import Data.Musical.Piece using (Piece)

data Sound : Set where
  rest    : Sound
  attack  : Pitch → Sound
  sustain : Pitch → Sound

soundPitch : Sound → Maybe Pitch
soundPitch rest        = nothing
soundPitch (attack p)  = just p
soundPitch (sustain p) = just p

private
  add-cancelˡ : ∀ m {d₁ d₂} → m + d₁ ≡ m + d₂ → d₁ ≡ d₂
  add-cancelˡ m {d₁} {d₂} eq =
    trans (sym (+-identityˡ d₁))
      (trans (cong (_+ d₁) (sym (+-inverseˡ m)))
        (trans (+-assoc (- m) m d₁)
          (trans (cong (λ x → (- m) + x) eq)
            (trans (sym (+-assoc (- m) m d₂))
              (trans (cong (_+ d₂) (+-inverseˡ m)) (+-identityˡ d₂))))))

  diff-unique : ∀ {m n} (f g : Diff m n) → Δ f ≡ Δ g
  diff-unique {m} (diff _ p₁) (diff _ p₂) = add-cancelˡ m (trans p₁ (sym p₂))

  mkDiff : ∀ m n → Diff m n
  mkDiff m n = diff (n - m)
    (trans (cong (λ x → m + x) (+-comm n (- m)))
      (trans (sym (+-assoc m (- m) n))
        (trans (cong (_+ n) (+-inverseʳ m)) (+-identityˡ n))))

MaybeHom : (zero : Pitch) → Maybe Pitch → Maybe Pitch → Set
MaybeHom zero (just p) (just q) = Diff (pitchToℤ zero p) (pitchToℤ zero q)
MaybeHom zero _        _        = ⊤

Maybe≈ : ∀ {zero x y} → MaybeHom zero x y → MaybeHom zero x y → Set
Maybe≈ {x = just _} {y = just _} f g = Δ f ≡ Δ g
Maybe≈                           _ _ = ⊤

MaybeId : ∀ {zero x} → MaybeHom zero x x
MaybeId {zero} {just p}  = diff (+ 0) (+-identityʳ (pitchToℤ zero p))
MaybeId {zero} {nothing} = tt

MaybeComp : ∀ {zero x y z} → MaybeHom zero y z → MaybeHom zero x y → MaybeHom zero x z
MaybeComp {zero} {just p}  {just q}  {just r} (diff d₂ p₂) (diff d₁ p₁) =
  diff (d₁ + d₂)
       (trans (sym (+-assoc (pitchToℤ zero p) d₁ d₂))
              (trans (cong (_+ d₂) p₁) p₂))
MaybeComp {zero} {just p}  {nothing} {just r} _ _ = mkDiff (pitchToℤ zero p) (pitchToℤ zero r)
MaybeComp {zero} {just _}  {_}       {nothing} _ _ = tt
MaybeComp {zero} {nothing} {_}       {_}       _ _ = tt

Maybe≈-refl : ∀ {zero x y} {f : MaybeHom zero x y} → Maybe≈ {zero} {x} {y} f f
Maybe≈-refl {x = just _} {y = just _} = refl
Maybe≈-refl {x = just _} {y = nothing} = tt
Maybe≈-refl {x = nothing}              = tt

Maybe≈-sym : ∀ {zero x y} {f g : MaybeHom zero x y} →
  Maybe≈ {zero} {x} {y} f g → Maybe≈ {zero} {x} {y} g f
Maybe≈-sym {x = just _} {y = just _} eq = sym eq
Maybe≈-sym {x = just _} {y = nothing} _ = tt
Maybe≈-sym {x = nothing}              _ = tt

Maybe≈-trans : ∀ {zero x y} {f g h : MaybeHom zero x y} →
  Maybe≈ {zero} {x} {y} f g → Maybe≈ {zero} {x} {y} g h → Maybe≈ {zero} {x} {y} f h
Maybe≈-trans {x = just _} {y = just _} eq₁ eq₂ = trans eq₁ eq₂
Maybe≈-trans {x = just _} {y = nothing} _ _    = tt
Maybe≈-trans {x = nothing}              _ _    = tt

Maybe≈-all : ∀ {zero x y} (f g : MaybeHom zero x y) → Maybe≈ {zero} {x} {y} f g
Maybe≈-all {x = just _} {y = just _} f g = diff-unique f g
Maybe≈-all {x = just _} {y = nothing} _ _ = tt
Maybe≈-all {x = nothing}              _ _ = tt

MaybePitchInterval : (zero : Pitch) → Category 0ℓ 0ℓ 0ℓ
MaybePitchInterval zero = record
  { Obj       = Maybe Pitch
  ; _⇒_       = MaybeHom zero
  ; _≈_       = λ {x} {y} → Maybe≈ {zero} {x} {y}
  ; id        = λ {x} → MaybeId {zero} {x}
  ; _∘_       = λ {x} {y} {z} → MaybeComp {zero} {x} {y} {z}
  ; assoc     = λ {a} {b} {c} {d} {f} {g} {h} →
      Maybe≈-all (MaybeComp (MaybeComp h g) f) (MaybeComp h (MaybeComp g f))
  ; sym-assoc = λ {a} {b} {c} {d} {f} {g} {h} →
      Maybe≈-all (MaybeComp h (MaybeComp g f)) (MaybeComp (MaybeComp h g) f)
  ; identityˡ = λ {a} {b} {f} → Maybe≈-all (MaybeComp MaybeId f) f
  ; identityʳ = λ {a} {b} {f} → Maybe≈-all (MaybeComp f MaybeId) f
  ; identity² = λ {A} → Maybe≈-all (MaybeComp (MaybeId {zero} {A}) (MaybeId {zero} {A})) (MaybeId {zero} {A})
  ; equiv     = record
      { refl  = Maybe≈-refl
      ; sym   = Maybe≈-sym
      ; trans = Maybe≈-trans
      }
  ; ∘-resp-≈  = λ {a} {b} {c} {f} {h} {g} {i} _ _ →
      Maybe≈-all (MaybeComp f g) (MaybeComp h i)
  }

transition : (zero : Pitch) (x y : Maybe Pitch) → MaybeHom zero x y
transition zero (just p) (just q) = mkDiff (pitchToℤ zero p) (pitchToℤ zero q)
transition zero (just _) nothing  = tt
transition zero nothing  _        = tt

fromPosetMap :
  ∀ {o ℓ₁ ℓ₂} {P : Poset o ℓ₁ ℓ₂} (zero : Pitch) →
  (Poset.Carrier P → Maybe Pitch) →
  Piece (TimeCat P) (MaybePitchInterval zero)
fromPosetMap zero f = record
  { F₀           = f
  ; F₁           = λ {x} {y} _ → transition zero (f x) (f y)
  ; identity     = λ {x} → Maybe≈-all (transition zero (f x) (f x)) (MaybeId {zero} {f x})
  ; homomorphism = λ {x} {y} {z} →
      Maybe≈-all (transition zero (f x) (f z))
                 (MaybeComp (transition zero (f y) (f z)) (transition zero (f x) (f y)))
  ; F-resp-≈     = λ {x} {y} _ → Maybe≈-refl {zero} {f x} {f y}
  }

------------------------------------------------------------------------
-- Articulation-aware SoundInterval
------------------------------------------------------------------------

SoundInterval : (zero : Pitch) → Category 0ℓ 0ℓ 0ℓ
SoundInterval zero = record
  { Obj       = Sound
  ; _⇒_       = λ x y → MaybeHom zero (soundPitch x) (soundPitch y)
  ; _≈_       = λ {x} {y} → Maybe≈ {zero} {soundPitch x} {soundPitch y}
  ; id        = λ {x} → MaybeId {zero} {soundPitch x}
  ; _∘_       = λ {x} {y} {z} → MaybeComp {zero} {soundPitch x} {soundPitch y} {soundPitch z}
  ; assoc     = λ {a} {b} {c} {d} {f} {g} {h} →
      Maybe≈-all (MaybeComp (MaybeComp h g) f) (MaybeComp h (MaybeComp g f))
  ; sym-assoc = λ {a} {b} {c} {d} {f} {g} {h} →
      Maybe≈-all (MaybeComp h (MaybeComp g f)) (MaybeComp (MaybeComp h g) f)
  ; identityˡ = λ {a} {b} {f} → Maybe≈-all (MaybeComp MaybeId f) f
  ; identityʳ = λ {a} {b} {f} → Maybe≈-all (MaybeComp f MaybeId) f
  ; identity² = λ {A} →
      Maybe≈-all (MaybeComp (MaybeId {zero} {soundPitch A}) (MaybeId {zero} {soundPitch A}))
                 (MaybeId {zero} {soundPitch A})
  ; equiv     = record
      { refl  = Maybe≈-refl
      ; sym   = Maybe≈-sym
      ; trans = Maybe≈-trans
      }
  ; ∘-resp-≈  = λ {a} {b} {c} {f} {h} {g} {i} _ _ →
      Maybe≈-all (MaybeComp f g) (MaybeComp h i)
  }

fromPosetSoundMap :
  ∀ {o ℓ₁ ℓ₂} {P : Poset o ℓ₁ ℓ₂} (zero : Pitch) →
  (Poset.Carrier P → Sound) →
  Piece (TimeCat P) (SoundInterval zero)
fromPosetSoundMap zero f = record
  { F₀           = f
  ; F₁           = λ {x} {y} _ → transition zero (soundPitch (f x)) (soundPitch (f y))
  ; identity     = λ {x} →
      Maybe≈-all (transition zero (soundPitch (f x)) (soundPitch (f x)))
                 (MaybeId {zero} {soundPitch (f x)})
  ; homomorphism = λ {x} {y} {z} →
      Maybe≈-all (transition zero (soundPitch (f x)) (soundPitch (f z)))
                 (MaybeComp (transition zero (soundPitch (f y)) (soundPitch (f z)))
                            (transition zero (soundPitch (f x)) (soundPitch (f y))))
  ; F-resp-≈     = λ {x} {y} _ → Maybe≈-refl {zero} {soundPitch (f x)} {soundPitch (f y)}
  }
```
