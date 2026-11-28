# Sounds over a Carrier

`Snd A` is the state of a voice at one time step: silent (`rest`), the
onset of a note (`attack a`), or a continuation of a note (`sustain a`).
It is parametric in the pitch type `A`, and, like `Octave` and
`Accidental`, lifts a `Setoid` on `A` to a `Setoid` on `Snd A`
(`SndSetoid`) with `Decidable` equality. Choosing which equivalence on
pitches to lift (spelling or well-tempered, see
`Data.Musical.Pitch.Equality`) is therefore a parameter, not a
decision baked into the datatype.

`Sound = Snd Pitch` is the instance used throughout the library.

```agda
module Data.Musical.Sound where

open import Level using (Level; _⊔_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Relation.Binary.Pointwise using (Pointwise)
import Data.Maybe.Relation.Binary.Pointwise as PW
open import Relation.Binary using (Rel; Setoid; IsEquivalence; Decidable)
open import Relation.Nullary using (yes; no)

open import Data.Musical.Pitch using (Pitch)

private
  variable
    c c′ r r′ : Level
    A : Set c
    B : Set c′

data Snd (A : Set c) : Set c where
  rest    : Snd A
  attack  : A → Snd A
  sustain : A → Snd A

Sound : Set
Sound = Snd Pitch

soundPitch : Snd A → Maybe A
soundPitch rest        = nothing
soundPitch (attack p)  = just p
soundPitch (sustain p) = just p

mapSnd : (A → B) → Snd A → Snd B
mapSnd f rest        = rest
mapSnd f (attack p)  = attack (f p)
mapSnd f (sustain p) = sustain (f p)

------------------------------------------------------------------------
-- Lifting an equivalence on pitches
------------------------------------------------------------------------

data SndEq {A : Set c} (R : Rel A r) : Rel (Snd A) (c ⊔ r) where
  rest≈    : SndEq R rest rest
  attack≈  : ∀ {p q} → R p q → SndEq R (attack p)  (attack q)
  sustain≈ : ∀ {p q} → R p q → SndEq R (sustain p) (sustain q)

module _ {A : Set c} {R : Rel A r} (eq : IsEquivalence R) where
  private module E = IsEquivalence eq

  SndEq-refl : ∀ {x} → SndEq R x x
  SndEq-refl {rest}      = rest≈
  SndEq-refl {attack _}  = attack≈  E.refl
  SndEq-refl {sustain _} = sustain≈ E.refl

  SndEq-sym : ∀ {x y} → SndEq R x y → SndEq R y x
  SndEq-sym rest≈         = rest≈
  SndEq-sym (attack≈ e)   = attack≈  (E.sym e)
  SndEq-sym (sustain≈ e)  = sustain≈ (E.sym e)

  SndEq-trans : ∀ {x y z} → SndEq R x y → SndEq R y z → SndEq R x z
  SndEq-trans rest≈         rest≈         = rest≈
  SndEq-trans (attack≈ e)   (attack≈ f)   = attack≈  (E.trans e f)
  SndEq-trans (sustain≈ e)  (sustain≈ f)  = sustain≈ (E.trans e f)

  SndEq-isEquivalence : IsEquivalence (SndEq R)
  SndEq-isEquivalence = record
    { refl = SndEq-refl ; sym = SndEq-sym ; trans = SndEq-trans }

SndSetoid : Setoid c r → Setoid c (c ⊔ r)
SndSetoid S = record
  { Carrier       = Snd (Setoid.Carrier S)
  ; _≈_           = SndEq (Setoid._≈_ S)
  ; isEquivalence = SndEq-isEquivalence (Setoid.isEquivalence S)
  }

SndEq-dec : {R : Rel A r} → Decidable R → Decidable (SndEq R)
SndEq-dec _≟_ rest        rest        = yes rest≈
SndEq-dec _≟_ rest        (attack _)  = no λ ()
SndEq-dec _≟_ rest        (sustain _) = no λ ()
SndEq-dec _≟_ (attack _)  rest        = no λ ()
SndEq-dec _≟_ (attack p)  (attack q)  with p ≟ q
... | yes e = yes (attack≈ e)
... | no ¬e = no λ { (attack≈ e) → ¬e e }
SndEq-dec _≟_ (attack _)  (sustain _) = no λ ()
SndEq-dec _≟_ (sustain _) rest        = no λ ()
SndEq-dec _≟_ (sustain _) (attack _)  = no λ ()
SndEq-dec _≟_ (sustain p) (sustain q) with p ≟ q
... | yes e = yes (sustain≈ e)
... | no ¬e = no λ { (sustain≈ e) → ¬e e }

-- Functions that respect the underlying equivalence respect the lifted one.
mapSnd-cong :
  {R : Rel A r} {R′ : Rel B r′} {f : A → B} →
  (∀ {p q} → R p q → R′ (f p) (f q)) →
  ∀ {x y} → SndEq R x y → SndEq R′ (mapSnd f x) (mapSnd f y)
mapSnd-cong g rest≈         = rest≈
mapSnd-cong g (attack≈ e)   = attack≈  (g e)
mapSnd-cong g (sustain≈ e)  = sustain≈ (g e)

-- Reading off the pitch respects the lifted equivalence.
soundPitch-cong :
  {R : Rel A r} {x y : Snd A} → SndEq R x y →
  Pointwise R (soundPitch x) (soundPitch y)
soundPitch-cong rest≈         = PW.nothing
soundPitch-cong (attack≈ e)   = PW.just e
soundPitch-cong (sustain≈ e)  = PW.just e
```

