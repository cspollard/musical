# Beat-Based Melody DSL

A declarative monophonic melody DSL at beat resolution, parametric in
`Time` (via any `Poset` with a beat-index map `Carrier P → ℕ`) and
`Piece`, with BMP duration combinators (`♩`, `♩₂`, `♩₃`, `♩₄`) and
Unicode accidental constructors (`♮`, `♭`, `♯`).

```agda
module Data.Musical.DSL.Beat where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Fin using (Fin; toℕ)
open import Data.Product using (_×_; _,_)
open import Data.Integer using (+_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; replicate; concatMap; foldr)
open import Function using (_∘_)
open import Relation.Binary using (Poset)

open import Data.Musical.Pitch using (Pitch; pitch)
open import Data.Musical.Pitch.Solfege using (Solfege; Do; Re; Mi; Fa; Sol; La; Ti)
open import Data.Musical.Pitch.Accidental using (Accidental; natural; flat; sharp)
open import Data.Musical.Time using (TimeCat; BeatPoset; BeatTime)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Music using (MaybePitchInterval; fromPosetMap; Sound; attack; sustain; soundPitch; SoundInterval; fromPosetSoundMap) renaming (rest to soundRest)

------------------------------------------------------------------------
-- Unicode accidental constructors
------------------------------------------------------------------------

♮ : ∀ {ℓ} {A : Set ℓ} → A → Accidental A
♮ = natural

♭ : ∀ {ℓ} {A : Set ℓ} → A → Accidental A
♭ = flat

♯ : ∀ {ℓ} {A : Set ℓ} → A → Accidental A
♯ = sharp

------------------------------------------------------------------------
-- Phrase AST
------------------------------------------------------------------------

infixr 5 _▻_

data Phrase : Set where
  empty  : Phrase
  event  : Maybe Pitch → Phrase
  hold   : ℕ → Maybe Pitch → Phrase
  _▻_    : Phrase → Phrase → Phrase
  repeat : ℕ → Phrase → Phrase

phrases : List Phrase → Phrase
phrases = foldr _▻_ empty

note : Pitch → Phrase
note = event ∘ just

rest : Phrase
rest = event nothing

------------------------------------------------------------------------
-- BMP duration combinators (in beats)
------------------------------------------------------------------------

scale : ℕ → Phrase → Phrase
scale k empty        = empty
scale k (event x)    = hold k x
scale k (hold j x)   = hold (k * j) x
scale k (p ▻ q)      = scale k p ▻ scale k q
scale k (repeat j p) = repeat j (scale k p)

♩ ♩₂ ♩₃ ♩₄ : Phrase → Phrase
♩  = scale 1
♩₂ = scale 2
♩₃ = scale 3
♩₄ = scale 4

rest₂ rest₃ rest₄ : Phrase
rest₂ = ♩₂ rest
rest₃ = ♩₃ rest
rest₄ = ♩₄ rest

------------------------------------------------------------------------
-- Pitch shorthands (with ♮, ♭, ♯)
------------------------------------------------------------------------

private
  mk : Solfege → (∀ {A : Set} → A → Accidental A) → ℕ → Phrase
  mk s acc oct = note (pitch s (+ oct) acc)

c  d  e  f  g  a  b  : ℕ → Phrase
c  = mk Do  ♮
d  = mk Re  ♮
e  = mk Mi  ♮
f  = mk Fa  ♮
g  = mk Sol ♮
a  = mk La  ♮
b  = mk Ti  ♮

c♯ d♯ e♯ f♯ g♯ a♯ b♯ : ℕ → Phrase
c♯ = mk Do  ♯
d♯ = mk Re  ♯
e♯ = mk Mi  ♯
f♯ = mk Fa  ♯
g♯ = mk Sol ♯
a♯ = mk La  ♯
b♯ = mk Ti  ♯

c♭ d♭ e♭ f♭ g♭ a♭ b♭ : ℕ → Phrase
c♭ = mk Do  ♭
d♭ = mk Re  ♭
e♭ = mk Mi  ♭
f♭ = mk Fa  ♭
g♭ = mk Sol ♭
a♭ = mk La  ♭
b♭ = mk Ti  ♭

------------------------------------------------------------------------
-- Compilation to beat streams and Pieces
------------------------------------------------------------------------

holdSound : ℕ → Maybe Pitch → List Sound
holdSound zero    _        = []
holdSound (suc k) nothing  = replicate (suc k) soundRest
holdSound (suc k) (just p) = attack p ∷ replicate k (sustain p)

toSoundList : Phrase → List Sound
toSoundList empty        = []
toSoundList (event x)    = holdSound 1 x
toSoundList (hold k x)   = holdSound k x
toSoundList (p ▻ q)      = toSoundList p ++ toSoundList q
toSoundList (repeat k p) = concatMap (λ _ → toSoundList p) (replicate k p)

lookupSound : List Sound → ℕ → Sound
lookupSound []       _       = soundRest
lookupSound (x ∷ _)  zero    = x
lookupSound (_ ∷ xs) (suc n) = lookupSound xs n

toList : Phrase → List (Maybe Pitch)
toList = Data.List.map soundPitch ∘ toSoundList

lookupBeat : List (Maybe Pitch) → ℕ → Maybe Pitch
lookupBeat []       _       = nothing
lookupBeat (x ∷ _)  zero    = x
lookupBeat (_ ∷ xs) (suc n) = lookupBeat xs n

toSoundPiece :
  ∀ {o ℓ₁ ℓ₂} {P : Poset o ℓ₁ ℓ₂} →
  (Poset.Carrier P → ℕ) →
  (ref : Pitch) →
  Phrase →
  Piece (TimeCat P) (SoundInterval ref)
toSoundPiece {P = P} idx ref ph = fromPosetSoundMap {P = P} ref (lookupSound (toSoundList ph) ∘ idx)

toPiece :
  ∀ {o ℓ₁ ℓ₂} {P : Poset o ℓ₁ ℓ₂} →
  (Poset.Carrier P → ℕ) →
  (ref : Pitch) →
  Phrase →
  Piece (TimeCat P) (MaybePitchInterval ref)
toPiece {P = P} idx ref ph = fromPosetMap {P = P} ref (lookupBeat (toList ph) ∘ idx)

beatIndex : (n : ℕ) → ℕ × Fin n → ℕ
beatIndex n (m , j) = m * n + toℕ j

toBeatSoundPiece :
  (n : ℕ) (ref : Pitch) →
  Phrase →
  Piece (BeatTime n) (SoundInterval ref)
toBeatSoundPiece n = toSoundPiece {P = BeatPoset n} (beatIndex n)

toBeatPiece :
  (n : ℕ) (ref : Pitch) →
  Phrase →
  Piece (BeatTime n) (MaybePitchInterval ref)
toBeatPiece n = toPiece {P = BeatPoset n} (beatIndex n)
```
