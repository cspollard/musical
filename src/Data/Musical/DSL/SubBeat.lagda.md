# Subdivided Beat DSL

A declarative melody DSL parameterized by an abstract `Time` category
and capability predicates (`HandlesQuarter Time`, `HandlesEighth Time`,
`HandlesSixteenth Time`) passed as plain implicit arguments (no
instance arguments).

```agda
module Data.Musical.DSL.SubBeat where

open import Level using (Level; 0ℓ)
open import Data.Bool using (T)
open import Data.Nat using (ℕ; NonZero; nonZero; zero; suc; _+_; _*_; _%_; _≡ᵇ_)
open import Data.Nat.DivMod using (_/_)
open import Data.Fin using (Fin; toℕ)
open import Data.Product using (_×_; _,_)
open import Data.Integer using (+_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; replicate; concatMap; foldr)
open import Data.Unit using (⊤; tt)
open import Function using (_∘_)

open import Categories.Category using (Category)

open import Data.Musical.Pitch using (Pitch; pitch)
open import Data.Musical.Pitch.Solfege using (Solfege; Do; Re; Mi; Fa; Sol; La; Ti)
open import Data.Musical.Pitch.Accidental using (Accidental; natural; flat; sharp)
open import Data.Musical.Time using (SubBeatPoset; SubBeatTime)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Music using (Sound; attack; sustain; SoundInterval; fromPosetSoundMap)
  renaming (rest to soundRest)

------------------------------------------------------------------------
-- Time capability predicates (no instances)
------------------------------------------------------------------------

record HandlesQuarter {t₁ t₂ t₃} (Time : Category t₁ t₂ t₃) : Set where
  constructor handlesQuarter
  field
    subdivisionsPerQuarter : ℕ
    {{nonZeroSub}}         : NonZero subdivisionsPerQuarter

record HandlesEighth {t₁ t₂ t₃} (Time : Category t₁ t₂ t₃) : Set where
  constructor handlesEighth
  field
    hq          : HandlesQuarter Time
    dividesTwo  : T (HandlesQuarter.subdivisionsPerQuarter hq % 2 ≡ᵇ 0)

record HandlesSixteenth {t₁ t₂ t₃} (Time : Category t₁ t₂ t₃) : Set where
  constructor handlesSixteenth
  field
    hq           : HandlesQuarter Time
    dividesFour  : T (HandlesQuarter.subdivisionsPerQuarter hq % 4 ≡ᵇ 0)

subBeatQuarter : ∀ n s → {nz : NonZero s} → HandlesQuarter (SubBeatTime n s)
subBeatQuarter n s {nz} = handlesQuarter s {{nz}}

subBeatEighth :
  ∀ n s → {nz : NonZero s} → {ok : T (s % 2 ≡ᵇ 0)} →
  HandlesEighth (SubBeatTime n s)
subBeatEighth n s {nz} {ok} = handlesEighth (subBeatQuarter n s {nz}) ok

subBeatSixteenth :
  ∀ n s → {nz : NonZero s} → {ok : T (s % 4 ≡ᵇ 0)} →
  HandlesSixteenth (SubBeatTime n s)
subBeatSixteenth n s {nz} {ok} = handlesSixteenth (subBeatQuarter n s {nz}) ok

------------------------------------------------------------------------
-- Phrase AST parameterized by Time
------------------------------------------------------------------------

infixr 5 _▻_

data SubPhrase {t₁ t₂ t₃} (Time : Category t₁ t₂ t₃) : Set where
  empty  : SubPhrase Time
  hold   : ℕ → Maybe Pitch → SubPhrase Time
  _▻_    : SubPhrase Time → SubPhrase Time → SubPhrase Time
  repeat : ℕ → SubPhrase Time → SubPhrase Time

phrases : ∀ {t₁ t₂ t₃} {Time : Category t₁ t₂ t₃} → List (SubPhrase Time) → SubPhrase Time
phrases = foldr _▻_ empty

note : ∀ {t₁ t₂ t₃} {Time : Category t₁ t₂ t₃} → ℕ → Pitch → SubPhrase Time
note d p = hold d (just p)

rest : ∀ {t₁ t₂ t₃} {Time : Category t₁ t₂ t₃} → ℕ → SubPhrase Time
rest d = hold d nothing

------------------------------------------------------------------------
-- Pitch builders
------------------------------------------------------------------------

private
  mk : Solfege → (∀ {A : Set} → A → Accidental A) → ℕ → Pitch
  mk sol acc oct = pitch sol (+ oct) acc

c  d  e  f  g  a  b  : ℕ → Pitch
c  = mk Do  natural
d  = mk Re  natural
e  = mk Mi  natural
f  = mk Fa  natural
g  = mk Sol natural
a  = mk La  natural
b  = mk Ti  natural

c♯ d♯ e♯ f♯ g♯ a♯ b♯ : ℕ → Pitch
c♯ = mk Do  sharp
d♯ = mk Re  sharp
e♯ = mk Mi  sharp
f♯ = mk Fa  sharp
g♯ = mk Sol sharp
a♯ = mk La  sharp
b♯ = mk Ti  sharp

c♭ d♭ e♭ f♭ g♭ a♭ b♭ : ℕ → Pitch
c♭ = mk Do  flat
d♭ = mk Re  flat
e♭ = mk Mi  flat
f♭ = mk Fa  flat
g♭ = mk Sol flat
a♭ = mk La  flat
b♭ = mk Ti  flat

------------------------------------------------------------------------
-- BMP duration combinators gated by Time capabilities
------------------------------------------------------------------------

private
  variable
    t₁ t₂ t₃ : Level

♩₄ : {Time : Category t₁ t₂ t₃} {hq : HandlesQuarter Time} → Pitch → SubPhrase Time
♩₄ {hq = hq} = note (4 * HandlesQuarter.subdivisionsPerQuarter hq)

♩₃ : {Time : Category t₁ t₂ t₃} {hq : HandlesQuarter Time} → Pitch → SubPhrase Time
♩₃ {hq = hq} = note (3 * HandlesQuarter.subdivisionsPerQuarter hq)

♩₂ : {Time : Category t₁ t₂ t₃} {hq : HandlesQuarter Time} → Pitch → SubPhrase Time
♩₂ {hq = hq} = note (2 * HandlesQuarter.subdivisionsPerQuarter hq)

♩ : {Time : Category t₁ t₂ t₃} {hq : HandlesQuarter Time} → Pitch → SubPhrase Time
♩ {hq = hq} = note (HandlesQuarter.subdivisionsPerQuarter hq)

♩· : {Time : Category t₁ t₂ t₃} {he : HandlesEighth Time} → Pitch → SubPhrase Time
♩· {he = he} =
  let s = HandlesQuarter.subdivisionsPerQuarter (HandlesEighth.hq he)
  in note (3 * ((s / 2) {{nonZero}}))

♪ : {Time : Category t₁ t₂ t₃} {he : HandlesEighth Time} → Pitch → SubPhrase Time
♪ {he = he} =
  let s = HandlesQuarter.subdivisionsPerQuarter (HandlesEighth.hq he)
  in note ((s / 2) {{nonZero}})

♬ : {Time : Category t₁ t₂ t₃} {hs : HandlesSixteenth Time} → Pitch → SubPhrase Time
♬ {hs = hs} =
  let s = HandlesQuarter.subdivisionsPerQuarter (HandlesSixteenth.hq hs)
  in note ((s / 4) {{nonZero}})

rest₄ : {Time : Category t₁ t₂ t₃} {hq : HandlesQuarter Time} → SubPhrase Time
rest₄ {hq = hq} = rest (4 * HandlesQuarter.subdivisionsPerQuarter hq)

rest₂ : {Time : Category t₁ t₂ t₃} {hq : HandlesQuarter Time} → SubPhrase Time
rest₂ {hq = hq} = rest (2 * HandlesQuarter.subdivisionsPerQuarter hq)

rest₁ : {Time : Category t₁ t₂ t₃} {hq : HandlesQuarter Time} → SubPhrase Time
rest₁ {hq = hq} = rest (HandlesQuarter.subdivisionsPerQuarter hq)

rest♪ : {Time : Category t₁ t₂ t₃} {he : HandlesEighth Time} → SubPhrase Time
rest♪ {he = he} =
  let s = HandlesQuarter.subdivisionsPerQuarter (HandlesEighth.hq he)
  in rest ((s / 2) {{nonZero}})

rest♬ : {Time : Category t₁ t₂ t₃} {hs : HandlesSixteenth Time} → SubPhrase Time
rest♬ {hs = hs} =
  let s = HandlesQuarter.subdivisionsPerQuarter (HandlesSixteenth.hq hs)
  in rest ((s / 4) {{nonZero}})

------------------------------------------------------------------------
-- Compilation to SubBeatTime
------------------------------------------------------------------------

holdSound : ℕ → Maybe Pitch → List Sound
holdSound zero    _        = []
holdSound (suc k) nothing  = replicate (suc k) soundRest
holdSound (suc k) (just p) = attack p ∷ replicate k (sustain p)

toSoundList : {Time : Category t₁ t₂ t₃} → SubPhrase Time → List Sound
toSoundList empty        = []
toSoundList (hold k x)   = holdSound k x
toSoundList (p ▻ q)      = toSoundList p ++ toSoundList q
toSoundList (repeat k p) = concatMap (λ _ → toSoundList p) (replicate k p)

lookupSound : List Sound → ℕ → Sound
lookupSound []       _       = soundRest
lookupSound (x ∷ _)  zero    = x
lookupSound (_ ∷ xs) (suc n) = lookupSound xs n

subBeatIndex : (n s : ℕ) → ℕ × (Fin n × Fin s) → ℕ
subBeatIndex n s (m , (b , sub)) = (m * n + toℕ b) * s + toℕ sub

toSubBeatPiece :
  (n s : ℕ) (ref : Pitch) →
  SubPhrase (SubBeatTime n s) →
  Piece (SubBeatTime n s) (SoundInterval ref)
toSubBeatPiece n s ref ph =
  fromPosetSoundMap {P = SubBeatPoset n s} ref (lookupSound (toSoundList ph) ∘ subBeatIndex n s)
```
