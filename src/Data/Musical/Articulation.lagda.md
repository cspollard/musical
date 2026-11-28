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
| `hold e` | `p` → `q`, `p ≡ q` | the note is held (**identity**) |
| `strike` | `p` → `q` | a new note is struck |

Identity is hold, so a functor out of a time category sends the identity
steps of a stretched piece to holds. Proofs in `hold` are ignored by the
equality of morphisms.

```agda
module Data.Musical.Articulation where

open import Level using (0ℓ)
open import Data.Maybe using (Maybe; just; nothing; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)

data Hom {A : Set} : Maybe A → Maybe A → Set where
  hrest   : Hom {A} nothing nothing
  hend    : ∀ {p} → Hom {A} (just p) nothing
  hbegin  : ∀ {q} → Hom {A} nothing (just q)
  hold    : ∀ {p q} → p ≡ q → Hom {A} (just p) (just q)
  strike  : ∀ {p q} → Hom {A} (just p) (just q)

idH : ∀ {A : Set} (x : Maybe A) → Hom x x
idH nothing  = hrest
idH (just p) = hold refl

-- `g` after `f`.
infixr 9 _∘H_
_∘H_ : ∀ {A : Set} {x y z : Maybe A} → Hom y z → Hom x y → Hom x z
hrest   ∘H hrest   = hrest
hrest   ∘H hend    = hend
hend    ∘H hbegin  = hrest
hend    ∘H hold _  = hend
hend    ∘H strike  = hend
hbegin  ∘H hrest   = hbegin
hbegin  ∘H hend    = strike
hold e  ∘H hbegin  = hbegin
hold e  ∘H hold e′ = hold (trans e′ e)
hold e  ∘H strike  = strike
strike  ∘H hbegin  = hbegin
strike  ∘H hold _  = strike
strike  ∘H strike  = strike

-- Equality forgets the proofs inside `hold`.
infix 4 _≐_
data _≐_ {A : Set} : ∀ {x y : Maybe A} → Hom x y → Hom x y → Set where
  ≐rest   : hrest ≐ hrest
  ≐end    : ∀ {p} → hend {A} {p} ≐ hend
  ≐begin  : ∀ {q} → hbegin {A} {q} ≐ hbegin
  ≐hold   : ∀ {p q} {e e′ : p ≡ q} → hold {A} e ≐ hold e′
  ≐strike : ∀ {p q} → strike {A} {p} {q} ≐ strike

≐-refl : ∀ {A : Set} {x y : Maybe A} {f : Hom x y} → f ≐ f
≐-refl {f = hrest}   = ≐rest
≐-refl {f = hend}    = ≐end
≐-refl {f = hbegin}  = ≐begin
≐-refl {f = hold _}  = ≐hold
≐-refl {f = strike}  = ≐strike

≐-sym : ∀ {A : Set} {x y : Maybe A} {f g : Hom x y} → f ≐ g → g ≐ f
≐-sym ≐rest   = ≐rest
≐-sym ≐end    = ≐end
≐-sym ≐begin  = ≐begin
≐-sym ≐hold   = ≐hold
≐-sym ≐strike = ≐strike

≐-trans : ∀ {A : Set} {x y : Maybe A} {f g h : Hom x y} → f ≐ g → g ≐ h → f ≐ h
≐-trans ≐rest   ≐rest   = ≐rest
≐-trans ≐end    ≐end    = ≐end
≐-trans ≐begin  ≐begin  = ≐begin
≐-trans ≐hold   ≐hold   = ≐hold
≐-trans ≐strike ≐strike = ≐strike

idˡ : ∀ {A : Set} {x y : Maybe A} {f : Hom x y} → idH y ∘H f ≐ f
idˡ {f = hrest}   = ≐rest
idˡ {f = hend}    = ≐end
idˡ {f = hbegin}  = ≐begin
idˡ {f = hold _}  = ≐hold
idˡ {f = strike}  = ≐strike

idʳ : ∀ {A : Set} {x y : Maybe A} {f : Hom x y} → f ∘H idH x ≐ f
idʳ {f = hrest}   = ≐rest
idʳ {f = hend}    = ≐end
idʳ {f = hbegin}  = ≐begin
idʳ {f = hold _}  = ≐hold
idʳ {f = strike}  = ≐strike

id² : ∀ {A : Set} {x : Maybe A} → idH x ∘H idH x ≐ idH x
id² {x = nothing} = ≐rest
id² {x = just _}  = ≐hold

assoc-≐ : ∀ {A : Set} {w x y z : Maybe A} (f : Hom w x) (g : Hom x y) (h : Hom y z) →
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

∘-resp-≐ : ∀ {A : Set} {x y z : Maybe A} {f h : Hom y z} {g i : Hom x y} →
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
Art : Set → Category 0ℓ 0ℓ 0ℓ
Art A = record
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

-- A change of equality is a function on pitches, lifted to a functor.
mapH : ∀ {A B : Set} (f : A → B) {x y : Maybe A} → Hom x y → Hom (map f x) (map f y)
mapH f hrest     = hrest
mapH f hend      = hend
mapH f hbegin    = hbegin
mapH f (hold e)  = hold (cong f e)
mapH f strike    = strike

mapH-∘ : ∀ {A B : Set} (f : A → B) {x y z : Maybe A} (g : Hom y z) (k : Hom x y) →
         mapH f (g ∘H k) ≐ mapH f g ∘H mapH f k
mapH-∘ f hrest hrest = ≐rest
mapH-∘ f hrest hend = ≐end
mapH-∘ f hend hbegin = ≐rest
mapH-∘ f hend (hold _) = ≐end
mapH-∘ f hend strike = ≐end
mapH-∘ f hbegin hrest = ≐begin
mapH-∘ f hbegin hend = ≐strike
mapH-∘ f (hold _) hbegin = ≐begin
mapH-∘ f (hold _) (hold _) = ≐hold
mapH-∘ f (hold _) strike = ≐strike
mapH-∘ f strike hbegin = ≐begin
mapH-∘ f strike (hold _) = ≐strike
mapH-∘ f strike strike = ≐strike

mapH-resp : ∀ {A B : Set} (f : A → B) {x y : Maybe A} {g h : Hom x y} →
            g ≐ h → mapH f g ≐ mapH f h
mapH-resp f ≐rest   = ≐rest
mapH-resp f ≐end    = ≐end
mapH-resp f ≐begin  = ≐begin
mapH-resp f ≐hold   = ≐hold
mapH-resp f ≐strike = ≐strike

mapArt : ∀ {A B : Set} → (A → B) → Functor (Art A) (Art B)
mapArt f = record
  { F₀           = map f
  ; F₁           = mapH f
  ; identity     = mapH-id f _
  ; homomorphism = mapH-∘ f _ _
  ; F-resp-≈     = mapH-resp f
  }
  where
    mapH-id : ∀ {A B : Set} (f : A → B) (x : Maybe A) → mapH f (idH x) ≐ idH (map f x)
    mapH-id f nothing  = ≐rest
    mapH-id f (just _) = ≐hold
```

## Stretching keeps one note

`onset p` is a functor out of the line of steps: silence at step `0`, then
the note `p` is begun at step `1` and held ever after. Every step `i ≤ j`
between two sounding steps is a `hold`.

Stretching is precomposition with `⌊·/k⌋`. Because functors preserve
identities, a step that the time map collapses (`⌊i/k⌋ = ⌊(i+1)/k⌋`) is the
identity, i.e. a hold: the stretched piece has one onset and then holds,
instead of re-striking the note each step as `Evolution` does.

```agda
open import Data.Nat using (ℕ; zero; suc; z≤n; s≤s; _≤_; _/_)
open import Data.Nat.DivMod using (/-monoˡ-≤)
open import Data.Nat.Properties using (≤-trans)
open import Categories.Functor using (_∘F_)
open import Data.Musical.TimeMaps using (LineTime; monoFunctor; LinePoset)

onset₀ : ∀ {A : Set} → A → ℕ → Maybe A
onset₀ p zero    = nothing
onset₀ p (suc _) = just p

-- Matches on the indices, not the order proof, so it computes on literals.
onset₁ : ∀ {A : Set} (p : A) {i j : ℕ} → i ≤ j → Hom (onset₀ p i) (onset₀ p j)
onset₁ p {zero}  {zero}  _ = hrest
onset₁ p {zero}  {suc j} _ = hbegin
onset₁ p {suc i} {suc j} _ = hold refl
onset₁ p {suc i} {zero}  ()

onset-id : ∀ {A : Set} (p : A) {i} (q : i ≤ i) → onset₁ p q ≐ idH (onset₀ p i)
onset-id p {zero}  _ = ≐rest
onset-id p {suc i} _ = ≐hold

onset-resp : ∀ {A : Set} (p : A) {i j} (f g : i ≤ j) → onset₁ p f ≐ onset₁ p g
onset-resp p {zero}  {zero}  _ _ = ≐rest
onset-resp p {zero}  {suc j} _ _ = ≐begin
onset-resp p {suc i} {suc j} _ _ = ≐hold
onset-resp p {suc i} {zero}  () _

onset-∘ : ∀ {A : Set} (p : A) {i j k} (f : i ≤ j) (g : j ≤ k) →
          onset₁ p (≤-trans f g) ≐ onset₁ p g ∘H onset₁ p f
onset-∘ p {zero}  {zero}  {zero}  _ _ = ≐rest
onset-∘ p {zero}  {zero}  {suc k} _ _ = ≐begin
onset-∘ p {zero}  {suc j} {suc k} _ _ = ≐begin
onset-∘ p {suc i} {suc j} {suc k} _ _ = ≐hold
onset-∘ p {zero}  {suc j} {zero}  _ ()
onset-∘ p {suc i} {zero}  {k}     () _
onset-∘ p {suc i} {suc j} {zero}  _ ()

-- Silence, then the note `p` from step 1 on.
onset : ∀ {A : Set} → A → Functor LineTime (Art A)
onset p = record
  { F₀           = onset₀ p
  ; F₁           = onset₁ p
  ; identity     = onset-id p _
  ; homomorphism = onset-∘ p _ _
  ; F-resp-≈     = λ {_} {_} {f} {g} _ → onset-resp p f g
  }

-- Stretch by 2: precompose with `⌊i/2⌋`.
decimate2 : Functor LineTime LineTime
decimate2 = monoFunctor {P = LinePoset} {Q = LinePoset} (λ i → i / 2) (/-monoˡ-≤ 2)

stretched : ∀ {A : Set} → A → Functor LineTime (Art A)
stretched p = onset p ∘F decimate2

-- Step i → i+1 of the stretched piece, read off as a morphism.
stretchStep : ∀ {A : Set} (p : A) (i : ℕ) → Hom (Functor.F₀ (stretched p) i) (Functor.F₀ (stretched p) (suc i))
stretchStep p i = Functor.F₁ (stretched p) (n≤1+n i)
  where open import Data.Nat.Properties using (n≤1+n)

-- The stretched note begins once, at step 2, and is then held; no step
-- re-strikes it.
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

stretch-0 : stretchStep 0 0 ≐ hrest
stretch-0 = ≐rest

stretch-1 : stretchStep 0 1 ≐ hbegin
stretch-1 = ≐begin

stretch-2 : stretchStep 0 2 ≐ hold refl
stretch-2 = ≐hold

stretch-3 : stretchStep 0 3 ≐ hold refl
stretch-3 = ≐hold
```
