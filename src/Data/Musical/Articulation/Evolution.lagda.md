# From `Evolution` to articulation states

`Evolution E` records articulation in the **objects** (`rest`, `attack p`,
`sustain p`); `Art` records it in the **morphisms**. Because `Evolution E`
is the free category on its steps, a functor out of it is determined by
where it sends one step, and the laws are the free ones.

`articulate E : Evolution E ⇒ Art (setoid E)` forgets the attack/sustain
tag on objects (`state`) and reads it back from the step:

| step | image |
|---|---|
| `toRest` | `hrest` from a rest, otherwise `hend` |
| `toAttack q` | `hbegin` from a rest, otherwise `strike` |
| `holdAttack e`, `holdSustain e` | `hold e` |

Composing with `streamPiece` gives every stream piece in `Art` without
reproving any walk lemma.

```agda
open import Data.Musical.Pitch.Equality using (PitchEq)

module Data.Musical.Articulation.Evolution (E : PitchEq) where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; _∷_; [])
open import Data.Nat using (ℕ)
open import Data.Nat.Properties using (n≤1+n)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (Star; ε; _◅_; _◅◅_)

open import Categories.Functor using (Functor; _∘F_)
open import Categories.Category.Construction.PathCategory using (PathCategory)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Sound using (Sound; rest; attack; sustain)
open import Data.Musical.Evolution E using (Step; toRest; toAttack; holdAttack; holdSustain; Evolution; SoundQuiver; Legal; lcons; lone; linePiece)
open import Data.Musical.TimeMaps using (LineTime)
open import Data.Musical.Articulation (PitchEq.setoid E)
import Data.Quiver.Paths as QP
open QP.Paths SoundQuiver using (_≈*_) renaming (ε to ε≈; _◅_ to _◅≈_)

state : Sound → Maybe Pitch
state rest        = nothing
state (attack p)  = just p
state (sustain p) = just p

edge : ∀ {x y} → Step x y → Hom (state x) (state y)
edge {rest}      toRest         = hrest
edge {attack _}  toRest         = hend
edge {sustain _} toRest         = hend
edge {rest}      (toAttack q)   = hbegin
edge {attack _}  (toAttack q)   = strike
edge {sustain _} (toAttack q)   = strike
edge (holdAttack e)             = hold e
edge (holdSustain e)            = hold e

-- Which step is used between two sounds does not matter.
edge-irrel : ∀ {x y} (s t : Step x y) → edge s ≐ edge t
edge-irrel {rest}      toRest         toRest         = ≐rest
edge-irrel {attack _}  toRest         toRest         = ≐end
edge-irrel {sustain _} toRest         toRest         = ≐end
edge-irrel {rest}      (toAttack _)   (toAttack _)   = ≐begin
edge-irrel {attack _}  (toAttack _)   (toAttack _)   = ≐strike
edge-irrel {sustain _} (toAttack _)   (toAttack _)   = ≐strike
edge-irrel (holdAttack _)  (holdAttack _)  = ≐hold
edge-irrel (holdSustain _) (holdSustain _) = ≐hold

path : ∀ {x y} → Star Step x y → Hom (state x) (state y)
path ε       = idH _
path (s ◅ p) = path p ∘H edge s

path-++ : ∀ {x y z} (f : Star Step x y) (g : Star Step y z) →
          path (f ◅◅ g) ≐ path g ∘H path f
path-++ ε g = ≐-sym idʳ
path-++ (s ◅ f) g =
  ≐-trans (∘-resp-≐ (path-++ f g) ≐-refl)
          (assoc-≐ (edge s) (path f) (path g))

path-resp : ∀ {x y} {f g : Star Step x y} → f ≈* g → path f ≐ path g
path-resp ε≈        = ≐-refl
path-resp (e ◅≈ r)  = ∘-resp-≐ (path-resp r) (edge-irrel _ _)

-- The functor `Evolution E ⇒ Art`.
articulate : Functor (Evolution) Art
articulate = record
  { F₀           = state
  ; F₁           = path
  ; identity     = ≐-refl
  ; homomorphism = λ {_ _ _} {f} {g} → path-++ f g
  ; F-resp-≈     = path-resp
  }

-- Every legal stream is a piece over `LineTime` in `Art`.
artPiece : ∀ xs → Legal xs → Functor LineTime Art
artPiece xs l = articulate ∘F linePiece xs l

-- rest, attack, sustain, rest: begin, hold, end, then silence.
module _ (p : Pitch) where
  private module Eq = PitchEq E

  tie : List Sound
  tie = rest ∷ attack p ∷ sustain p ∷ rest ∷ []

  tie-legal : Legal tie
  tie-legal = lcons (toAttack p) (lcons (holdAttack Eq.refl)
                (lcons toRest (lone rest)))

  stepAt : (i : ℕ) → _
  stepAt i = Functor.F₁ (artPiece tie tie-legal) (n≤1+n i)

  tie-0 : stepAt 0 ≐ hbegin
  tie-0 = ≐begin

  tie-1 : stepAt 1 ≐ hold Eq.refl
  tie-1 = ≐hold

  tie-2 : stepAt 2 ≐ hend
  tie-2 = ≐end

  tie-3 : stepAt 3 ≐ hrest
  tie-3 = ≐rest
```
