# Reading an articulation piece as sounds

An `Art` piece over the line of steps keeps the pitch state at each step
in its objects, and the attack/hold distinction in the morphisms between
consecutive steps. `lineSounds N p` reads the first `N` steps back as a
stream of `Sound`s, which every exporter already understands:

| step morphism into the step | sound |
|---|---|
| `hrest`, `hend` | `rest` |
| `hbegin`, `strike` | `attack q` |
| `hold e` | `sustain q` |

The first step has no incoming morphism, so a sounding state there is an
attack. (`toEvents` reads an orphan `sustain` at the start the same way.)

```agda
open import Data.Musical.Pitch.Equality using (PitchEq)

module Data.Musical.Articulation.Sounds (E : PitchEq) where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using (n≤1+n)

open import Categories.Functor using (Functor)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Sound using (Sound; rest; attack; sustain)
open import Data.Musical.TimeMaps using (LineTime)
open import Data.Musical.Articulation (PitchEq.setoid E)

-- The sound that a step morphism delivers.
soundOf : ∀ {x y} → Hom x y → Sound
soundOf hrest              = rest
soundOf hend               = rest
soundOf (hbegin {q})       = attack q
soundOf (strike {q = q})   = attack q
soundOf (hold {q = q} _)   = sustain q

-- A state with no incoming step.
initial : Maybe Pitch → Sound
initial nothing  = rest
initial (just q) = attack q

-- The first `N` steps of a piece over the line.
lineSounds : ℕ → Functor LineTime Art → List Sound
lineSounds zero    p = []
lineSounds (suc N) p = initial (Functor.F₀ p 0) ∷ go 0 N
  where
    go : ℕ → ℕ → List Sound
    go i zero    = []
    go i (suc k) = soundOf (Functor.F₁ p (n≤1+n i)) ∷ go (suc i) k
```
