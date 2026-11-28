# Articulation as morphisms

Prototype. In `Evolution` a note's *attack* is part of the object (`Snd`), so
reindexing a piece along a time map (stretching) repeats the attack and
reads as repeated notes. Here the articulation lives in the **morphisms**:
the objects are *states* (`nothing` = rest, `just p` = sounding `p`), and a
morphism says what happens across a step:

| morphism | from → to | meaning |
|---|---|---|
| `hrest` | rest → rest | silence continues |
| `hend` | `p` → rest | the note stops |
| `hbegin` | rest → `q` | a note starts |
| `hold e` | `p` → `q`, `p ≈ q` | the note is held (**identity**) |
| `strike` | `p` → `q` | a new note is struck |

Identity is hold, so a functor out of a time category sends the identity
steps of a stretched piece to holds. Proofs in `hold` are ignored by the
equality of morphisms.

```agda
open import Level using (0ℓ)
open import Relation.Binary using (Setoid)

module Data.Musical.Articulation (S : Setoid 0ℓ 0ℓ) where

open import Data.Maybe using (Maybe; just; nothing)
open import Categories.Category using (Category)

open Setoid S renaming (Carrier to A)

data Hom : Maybe A → Maybe A → Set where
  hrest   : Hom nothing nothing
  hend    : ∀ {p} → Hom (just p) nothing
  hbegin  : ∀ {q} → Hom nothing (just q)
  hold    : ∀ {p q} → p ≈ q → Hom (just p) (just q)
  strike  : ∀ {p q} → Hom (just p) (just q)

idH : ∀ (x : Maybe A) → Hom x x
idH nothing  = hrest
idH (just p) = hold (Setoid.refl S)

-- `g` after `f`.
infixr 9 _∘H_
_∘H_ : ∀ {x y z : Maybe A} → Hom y z → Hom x y → Hom x z
hrest   ∘H hrest   = hrest
hrest   ∘H hend    = hend
hend    ∘H hbegin  = hrest
hend    ∘H hold _  = hend
hend    ∘H strike  = hend
hbegin  ∘H hrest   = hbegin
hbegin  ∘H hend    = strike
hold e  ∘H hbegin  = hbegin
hold e  ∘H hold e′ = hold (Setoid.trans S e′ e)
hold e  ∘H strike  = strike
strike  ∘H hbegin  = hbegin
strike  ∘H hold _  = strike
strike  ∘H strike  = strike

-- Equality forgets the proofs inside `hold`.
infix 4 _≐_
data _≐_ : ∀ {x y : Maybe A} → Hom x y → Hom x y → Set where
  ≐rest   : hrest ≐ hrest
  ≐end    : ∀ {p} → hend {p} ≐ hend
  ≐begin  : ∀ {q} → hbegin {q} ≐ hbegin
  ≐hold   : ∀ {p q} {e e′ : p ≈ q} → hold e ≐ hold e′
  ≐strike : ∀ {p q} → strike {p} {q} ≐ strike

≐-refl : ∀ {x y : Maybe A} {f : Hom x y} → f ≐ f
≐-refl {f = hrest}   = ≐rest
≐-refl {f = hend}    = ≐end
≐-refl {f = hbegin}  = ≐begin
≐-refl {f = hold _}  = ≐hold
≐-refl {f = strike}  = ≐strike

≐-sym : ∀ {x y : Maybe A} {f g : Hom x y} → f ≐ g → g ≐ f
≐-sym ≐rest   = ≐rest
≐-sym ≐end    = ≐end
≐-sym ≐begin  = ≐begin
≐-sym ≐hold   = ≐hold
≐-sym ≐strike = ≐strike

≐-trans : ∀ {x y : Maybe A} {f g h : Hom x y} → f ≐ g → g ≐ h → f ≐ h
≐-trans ≐rest   ≐rest   = ≐rest
≐-trans ≐end    ≐end    = ≐end
≐-trans ≐begin  ≐begin  = ≐begin
≐-trans ≐hold   ≐hold   = ≐hold
≐-trans ≐strike ≐strike = ≐strike

idˡ : ∀ {x y : Maybe A} {f : Hom x y} → idH y ∘H f ≐ f
idˡ {f = hrest}   = ≐rest
idˡ {f = hend}    = ≐end
idˡ {f = hbegin}  = ≐begin
idˡ {f = hold _}  = ≐hold
idˡ {f = strike}  = ≐strike

idʳ : ∀ {x y : Maybe A} {f : Hom x y} → f ∘H idH x ≐ f
idʳ {f = hrest}   = ≐rest
idʳ {f = hend}    = ≐end
idʳ {f = hbegin}  = ≐begin
idʳ {f = hold _}  = ≐hold
idʳ {f = strike}  = ≐strike

id² : ∀ {x : Maybe A} → idH x ∘H idH x ≐ idH x
id² {x = nothing} = ≐rest
id² {x = just _}  = ≐hold

assoc-≐ : ∀ {w x y z : Maybe A} (f : Hom w x) (g : Hom x y) (h : Hom y z) →
          (h ∘H g) ∘H f ≐ h ∘H (g ∘H f)
assoc-≐ hrest hrest hrest = ≐rest
assoc-≐ hrest hrest hbegin = ≐begin
assoc-≐ hrest hbegin hend = ≐rest
assoc-≐ hrest hbegin (hold _) = ≐begin
assoc-≐ hrest hbegin strike = ≐begin
assoc-≐ hend hrest hrest = ≐end
assoc-≐ hend hrest hbegin = ≐strike
assoc-≐ hend hbegin hend = ≐end
assoc-≐ hend hbegin (hold _) = ≐strike
assoc-≐ hend hbegin strike = ≐strike
assoc-≐ hbegin hend hrest = ≐rest
assoc-≐ hbegin hend hbegin = ≐begin
assoc-≐ hbegin (hold _) hend = ≐rest
assoc-≐ hbegin (hold _) (hold _) = ≐begin
assoc-≐ hbegin (hold _) strike = ≐begin
assoc-≐ hbegin strike hend = ≐rest
assoc-≐ hbegin strike (hold _) = ≐begin
assoc-≐ hbegin strike strike = ≐begin
assoc-≐ (hold _) hend hrest = ≐end
assoc-≐ (hold _) hend hbegin = ≐strike
assoc-≐ (hold _) (hold _) hend = ≐end
assoc-≐ (hold _) (hold _) (hold _) = ≐hold
assoc-≐ (hold _) (hold _) strike = ≐strike
assoc-≐ (hold _) strike hend = ≐end
assoc-≐ (hold _) strike (hold _) = ≐strike
assoc-≐ (hold _) strike strike = ≐strike
assoc-≐ strike hend hrest = ≐end
assoc-≐ strike hend hbegin = ≐strike
assoc-≐ strike (hold _) hend = ≐end
assoc-≐ strike (hold _) (hold _) = ≐strike
assoc-≐ strike (hold _) strike = ≐strike
assoc-≐ strike strike hend = ≐end
assoc-≐ strike strike (hold _) = ≐strike
assoc-≐ strike strike strike = ≐strike

∘-resp-≐ : ∀ {x y z : Maybe A} {f h : Hom y z} {g i : Hom x y} →
           f ≐ h → g ≐ i → f ∘H g ≐ h ∘H i
∘-resp-≐ ≐rest ≐rest = ≐rest
∘-resp-≐ ≐rest ≐end = ≐end
∘-resp-≐ ≐end ≐begin = ≐rest
∘-resp-≐ ≐end ≐hold = ≐end
∘-resp-≐ ≐end ≐strike = ≐end
∘-resp-≐ ≐begin ≐rest = ≐begin
∘-resp-≐ ≐begin ≐end = ≐strike
∘-resp-≐ ≐hold ≐begin = ≐begin
∘-resp-≐ ≐hold ≐hold = ≐hold
∘-resp-≐ ≐hold ≐strike = ≐strike
∘-resp-≐ ≐strike ≐begin = ≐begin
∘-resp-≐ ≐strike ≐hold = ≐strike
∘-resp-≐ ≐strike ≐strike = ≐strike

-- The category of states and articulations over `A`.
Art : Category 0ℓ 0ℓ 0ℓ
Art = record
  { Obj       = Maybe A
  ; _⇒_       = Hom
  ; _≈_       = _≐_
  ; id        = λ {x} → idH x
  ; _∘_       = _∘H_
  ; assoc     = assoc-≐ _ _ _
  ; sym-assoc = ≐-sym (assoc-≐ _ _ _)
  ; identityˡ = idˡ
  ; identityʳ = idʳ
  ; identity² = id²
  ; equiv     = record { refl = ≐-refl ; sym = ≐-sym ; trans = ≐-trans }
  ; ∘-resp-≈  = ∘-resp-≐
  }
```
