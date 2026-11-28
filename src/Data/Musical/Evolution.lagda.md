# Evolution: a category whose morphisms are legal histories

In a thin category of sounds, any two sounds are connected by a unique
morphism, so every function from time to `Sound` is automatically a
functor and the functor laws say nothing. This module gives `Sound` a
category in which morphisms record **how** one state evolves into
another, and where functoriality is a genuine constraint.

The module is parametrised by a `PitchEq` (see
`Data.Musical.Pitch.Equality`): the notion of "same pitch" used to decide
when a note may be sustained. `Evolution spelling` forbids a tie from
C♯ to D♭; `Evolution tempered` allows it. `Data.Musical.Evolution.Change`
shows that `E ⊑ F` induces a functor `Evolution E → Evolution F`.

- `Step x y` says that `y` may immediately follow `x` in a stream of
  sounds. Anything may be followed by a rest or by a fresh attack, but a
  `sustain q` may only follow an `attack p` or `sustain p` with `p ≈ q`.
- `Evolution` is the **free category** on this graph (agda-categories'
  `PathCategory`): a morphism `x ⇒ y` is a path of legal steps, that is,
  the whole history from `x` to `y`.
- Between two given sounds there is at most one *kind* of step (the
  endpoints determine the constructor), so equality of edges is
  proof-irrelevant in the `≈`-witnesses; equality of morphisms is then
  "same length, step by step". Paths of different length are never
  identified.
- A `Piece Time Evolution` is a stream together with a legality witness:
  `streamPiece` builds one from `f : ℕ → Sound` and a proof that each
  consecutive pair is a `Step`. A stream with an orphan sustain has no
  such piece. `legal?` decides legality of finite streams.

```agda
open import Data.Musical.Pitch.Equality using (PitchEq)

module Data.Musical.Evolution (E : PitchEq) where

open import Level using (0ℓ)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤1+n; 1+n≰n; ≡-irrelevant)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary using (Poset)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (Star; ε; _◅_; _◅◅_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive.Properties
  using (◅◅-assoc)

open import Categories.Category using (Category)
open import Data.Quiver using (Quiver)

open import Data.Musical.Time
  using (TimeCat; BeatTime; BeatPoset; beatIdx; beatIdx-mono
        ; SubBeatTime; SubBeatPoset; subBeatIdx; subBeatIdx-mono)
open import Data.Musical.TimeMaps using (LinePoset; LineTime; beatToLine; subBeatToLine)
open import Data.Musical.Piece using (Piece; reindexTime)
open import Categories.Functor using (Functor)
open import Data.Musical.Sound using (Sound; rest; attack; sustain)

open PitchEq E using (_≈_; _≟_)

------------------------------------------------------------------------
-- Legal single steps
------------------------------------------------------------------------

data Step : Sound → Sound → Set where
  toRest      : ∀ {x} → Step x rest
  toAttack    : ∀ {x} q → Step x (attack q)
  holdAttack  : ∀ {p q} → p ≈ q → Step (attack p)  (sustain q)
  holdSustain : ∀ {p q} → p ≈ q → Step (sustain p) (sustain q)

step? : ∀ x y → Dec (Step x y)
step? x rest        = yes toRest
step? x (attack q)  = yes (toAttack q)
step? rest        (sustain q) = no λ ()
step? (attack p)  (sustain q) with p ≟ q
... | yes eq = yes (holdAttack eq)
... | no ¬eq = no λ { (holdAttack eq) → ¬eq eq }
step? (sustain p) (sustain q) with p ≟ q
... | yes eq = yes (holdSustain eq)
... | no ¬eq = no λ { (holdSustain eq) → ¬eq eq }

SoundQuiver : Quiver 0ℓ 0ℓ 0ℓ
SoundQuiver = record
  { Obj   = Sound
  ; _⇒_   = Step
  ; _≈_   = λ _ _ → ⊤
  ; equiv = record { refl = tt ; sym = λ _ → tt ; trans = λ _ _ → tt }
  }

open import Categories.Category.Construction.PathCategory SoundQuiver
  using (PathCategory)
import Data.Quiver.Paths as QP
module P = QP.Paths SoundQuiver
open P using (≡⇒≈*)

-- Objects are sounds; a morphism is a legal history from one to another.
Evolution : Category 0ℓ 0ℓ 0ℓ
Evolution = PathCategory

pathLength : ∀ {x y} → Star Step x y → ℕ
pathLength ε        = 0
pathLength (_ ◅ p)  = suc (pathLength p)

------------------------------------------------------------------------
-- Legal finite streams
------------------------------------------------------------------------

data Legal : List Sound → Set where
  lnil  : Legal []
  lone  : ∀ x → Legal (x ∷ [])
  lcons : ∀ {x y ys} → Step x y → Legal (y ∷ ys) → Legal (x ∷ y ∷ ys)

legal? : ∀ xs → Dec (Legal xs)
legal? []           = yes lnil
legal? (x ∷ [])     = yes (lone x)
legal? (x ∷ y ∷ ys) with step? x y | legal? (y ∷ ys)
... | yes s | yes l = yes (lcons s l)
... | no ¬s | _     = no λ { (lcons s _) → ¬s s }
... | _     | no ¬l = no λ { (lcons _ l) → ¬l l }

-- The stream a finite list denotes: silence after its end.
at : List Sound → ℕ → Sound
at []       _       = rest
at (x ∷ _)  zero    = x
at (_ ∷ xs) (suc i) = at xs i

legal-step : ∀ {xs} → Legal xs → ∀ i → Step (at xs i) (at xs (suc i))
legal-step lnil         i       = toRest
legal-step (lone x)     zero    = toRest
legal-step (lone x)     (suc i) = toRest
legal-step (lcons s l)  zero    = s
legal-step (lcons s l)  (suc i) = legal-step l i

------------------------------------------------------------------------
-- Walking along a legal stream
------------------------------------------------------------------------

-- `i ⇝ j`: j is reached from i by successive increments (so i ≤ j).
-- (`here` carries an equation rather than repeating an index, which
-- keeps pattern matching K-free.)
data _⇝_ (i : ℕ) : ℕ → Set where
  here  : ∀ {j} → i ≡ j → i ⇝ j
  there : ∀ {j} → i ⇝ j → i ⇝ suc j

trans⇝ : ∀ {i j k} → i ⇝ j → j ⇝ k → i ⇝ k
trans⇝ r (here refl) = r
trans⇝ r (there s)   = there (trans⇝ r s)

to≤ : ∀ {i j} → i ⇝ j → i ≤ j
to≤ (here refl) = ≤-refl
to≤ (there r)   = m≤n⇒m≤1+n (to≤ r)

zero⇝ : ∀ j → zero ⇝ j
zero⇝ zero    = here refl
zero⇝ (suc j) = there (zero⇝ j)

suc⇝ : ∀ {i j} → i ⇝ j → suc i ⇝ suc j
suc⇝ (here refl) = here refl
suc⇝ (there r)   = there (suc⇝ r)

from≤ : ∀ {i j} → i ≤ j → i ⇝ j
from≤ (z≤n {j}) = zero⇝ j
from≤ (s≤s p)   = suc⇝ (from≤ p)

⇝-irrelevant : ∀ {i j} (r s : i ⇝ j) → r ≡ s
⇝-irrelevant (here e)    (here e')   = cong here (≡-irrelevant e e')
⇝-irrelevant (here refl) (there s)   = ⊥-elim (1+n≰n (to≤ s))
⇝-irrelevant (there r)   (here refl) = ⊥-elim (1+n≰n (to≤ r))
⇝-irrelevant (there r)   (there s)   = cong there (⇝-irrelevant r s)

◅◅-idʳ : ∀ {x y} (p : Star Step x y) → p ◅◅ ε ≡ p
◅◅-idʳ ε       = refl
◅◅-idʳ (x ◅ p) = cong (x ◅_) (◅◅-idʳ p)

module _ (f : ℕ → Sound) (legal : ∀ i → Step (f i) (f (suc i))) where

  walk : ∀ {i j} → i ⇝ j → Star Step (f i) (f j)
  walk (here refl) = ε
  walk (there r) = walk r ◅◅ (legal _ ◅ ε)

  walk-trans :
    ∀ {i j k} (r : i ⇝ j) (s : j ⇝ k) →
    walk (trans⇝ r s) ≡ walk r ◅◅ walk s
  walk-trans r (here refl) = sym (◅◅-idʳ (walk r))
  walk-trans r (there s) =
    trans (cong (_◅◅ (legal _ ◅ ε)) (walk-trans r s))
          (◅◅-assoc (walk r) (walk s) (legal _ ◅ ε))

------------------------------------------------------------------------
-- Pieces from legal streams
------------------------------------------------------------------------

-- Any time poset with a monotone index into ℕ.
streamPiece :
  ∀ {o ℓ₁ ℓ₂} {P : Poset o ℓ₁ ℓ₂}
  (idx : Poset.Carrier P → ℕ) →
  (∀ {x y} → Poset._≤_ P x y → idx x ≤ idx y) →
  (f : ℕ → Sound) → (∀ i → Step (f i) (f (suc i))) →
  Piece (TimeCat P) Evolution
streamPiece {P = P} idx mono f legal = record
  { F₀           = λ x → f (idx x)
  ; F₁           = λ p → walk f legal (from≤ (mono p))
  ; identity     = λ {x} →
      ≡⇒≈* (cong (walk f legal)
              (⇝-irrelevant (from≤ (mono (Poset.refl P {x}))) (here refl)))
  ; homomorphism = λ {x y z} {g h} →
      ≡⇒≈* (trans (cong (walk f legal)
                    (⇝-irrelevant (from≤ (mono (Poset.trans P g h)))
                                  (trans⇝ (from≤ (mono g)) (from≤ (mono h)))))
                  (walk-trans f legal (from≤ (mono g)) (from≤ (mono h))))
  ; F-resp-≈     = λ {x y} {g h} _ →
      ≡⇒≈* (cong (walk f legal) (⇝-irrelevant (from≤ (mono g)) (from≤ (mono h))))
  }

-- A finite stream gives a piece exactly when it is legal.
beatPiece :
  ∀ n (xs : List Sound) → Legal xs → Piece (BeatTime n) Evolution
beatPiece n xs l =
  streamPiece {P = BeatPoset n} (beatIdx n) (beatIdx-mono n) (at xs) (legal-step l)

beatPiece? : ∀ n (xs : List Sound) → Maybe (Piece (BeatTime n) Evolution)
beatPiece? n xs with legal? xs
... | yes l = just (beatPiece n xs l)
... | no _  = nothing

-- The same on the sub-beat grid (`s` steps per beat).
subBeatPiece :
  ∀ n s (xs : List Sound) → Legal xs → Piece (SubBeatTime n s) Evolution
subBeatPiece n s xs l =
  streamPiece {P = SubBeatPoset n s} (subBeatIdx n s) (subBeatIdx-mono n s)
    (at xs) (legal-step l)

subBeatPiece? :
  ∀ n s (xs : List Sound) → Maybe (Piece (SubBeatTime n s) Evolution)
subBeatPiece? n s xs with legal? xs
... | yes l = just (subBeatPiece n s xs l)
... | no _  = nothing

-- A piece over the line of steps; each meter hears it through its
-- functor into the line (`Data.Musical.TimeMaps`).
linePiece : (xs : List Sound) → Legal xs → Piece LineTime Evolution
linePiece xs l = streamPiece {P = LinePoset} (λ i → i) (λ le → le) (at xs) (legal-step l)

-- Beat and sub-beat pieces are line pieces reindexed along the meter.
beatPiece-via-line :
  ∀ n xs (l : Legal xs) x →
  Functor.F₀ (beatPiece n xs l) x
  ≡ Functor.F₀ (reindexTime (beatToLine n) (linePiece xs l)) x
beatPiece-via-line n xs l x = refl

subBeatPiece-via-line :
  ∀ n s xs (l : Legal xs) x →
  Functor.F₀ (subBeatPiece n s xs l) x
  ≡ Functor.F₀ (reindexTime (subBeatToLine n s) (linePiece xs l)) x
subBeatPiece-via-line n s xs l x = refl
```

