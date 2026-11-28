# Sequential composition

`Data.Musical.Polyphony` composes pieces *in parallel*. This module
composes them *in sequence*: play the first `L` steps of `p`, then continue
with `q` from its start.

Concatenation in `Evolution` is not free the way it is for thin
categories. A concatenated stream is a functor into `Evolution E` only if
the **join** is a legal step: the last sound of `p` must be able to
precede the first sound of `q`. A `rest` or an `attack` can follow
anything (`Free`); a `sustain` can only follow a note of the same pitch
under `E`. The join is therefore a real obligation, carried as an
argument of `seq` and discharged automatically when `q` starts with a rest
or attack.

Streams are functions `ℕ → Sound`; `cat L p q` is `p` for the first `L`
steps and `q` afterwards. The laws below hold on the nose, pointwise:

- `cat 0 p q = q` (left unit),
- `cat L p q` agrees with `p` before `L` and with `q` shifted after `L`,
- `cat` is associative.

```agda
open import Data.Musical.Pitch.Equality using (PitchEq)

module Data.Musical.Sequence (E : PitchEq) where

open import Data.Unit using (⊤; tt)
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; s≤s; z≤n)
open import Data.List using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import Data.Musical.Time using (BeatTime; BeatPoset; beatIdx; beatIdx-mono)
open import Data.Musical.Piece using (Piece)
open import Data.Musical.Sound using (Sound; rest; attack; sustain)
open import Data.Musical.Evolution E

------------------------------------------------------------------------
-- Concatenating streams
------------------------------------------------------------------------

Stream : Set
Stream = ℕ → Sound

-- Legality of a stream: every consecutive pair is a step.
LegalStream : Stream → Set
LegalStream f = ∀ i → Step (f i) (f (suc i))

-- `p` for the first `L` steps, then `q` from its start.
cat : ℕ → Stream → Stream → Stream
cat zero    p q i       = q i
cat (suc L) p q zero    = p 0
cat (suc L) p q (suc i) = cat L (λ j → p (suc j)) q i

-- What must hold at the join: the last sound of the first part (index
-- `L - 1`) may precede the first sound of the second. Nothing is required
-- when the first part is empty.
Join : ℕ → Stream → Stream → Set
Join zero    p q = ⊤
Join (suc k) p q = Step (p k) (q 0)

cat-legal :
  ∀ L p q → LegalStream p → LegalStream q → Join L p q → LegalStream (cat L p q)
cat-legal zero          p q lp lq j i       = lq i
cat-legal (suc zero)    p q lp lq j zero    = j
cat-legal (suc (suc L)) p q lp lq j zero    = lp 0
cat-legal (suc zero)    p q lp lq j (suc i) =
  cat-legal zero (λ k → p (suc k)) q (λ k → lp (suc k)) lq tt i
cat-legal (suc (suc L)) p q lp lq j (suc i) =
  cat-legal (suc L) (λ k → p (suc k)) q (λ k → lp (suc k)) lq j i

-- A rest or an attack can follow any sound, so such joins are free.
data Free : Sound → Set where
  free-rest   : Free rest
  free-attack : ∀ q → Free (attack q)

free⇒step : ∀ {x y} → Free y → Step x y
free⇒step free-rest       = toRest
free⇒step (free-attack q) = toAttack q

free-join : ∀ L p q → Free (q 0) → Join L p q
free-join zero    p q _ = tt
free-join (suc k) p q f = free⇒step f

------------------------------------------------------------------------
-- Laws
------------------------------------------------------------------------

cat-unitˡ : ∀ p q i → cat 0 p q i ≡ q i
cat-unitˡ p q i = refl

cat-prefix : ∀ L p q i → i < L → cat L p q i ≡ p i
cat-prefix (suc L) p q zero    _         = refl
cat-prefix (suc L) p q (suc i) (s≤s i<L) = cat-prefix L (λ j → p (suc j)) q i i<L

cat-suffix : ∀ L p q i → cat L p q (L + i) ≡ q i
cat-suffix zero    p q i = refl
cat-suffix (suc L) p q i = cat-suffix L (λ j → p (suc j)) q i

cat-assoc :
  ∀ L M p q r i →
  cat (L + M) (cat L p q) r i ≡ cat L p (cat M q r) i
cat-assoc zero    M p q r i       = refl
cat-assoc (suc L) M p q r zero    = refl
cat-assoc (suc L) M p q r (suc i) = cat-assoc L M (λ j → p (suc j)) q r i

------------------------------------------------------------------------
-- Finite legal lists
------------------------------------------------------------------------

-- The same join condition for lists: the last sound of `xs` may precede
-- the first sound of `ys`.
Joins : List Sound → List Sound → Set
Joins []            ys        = ⊤
Joins (x ∷ [])      []        = ⊤
Joins (x ∷ [])      (y ∷ _)   = Step x y
Joins (x ∷ x′ ∷ xs) ys        = Joins (x′ ∷ xs) ys

legal-++ :
  ∀ xs ys → Legal xs → Legal ys → Joins xs ys → Legal (xs ++ ys)
legal-++ []            ys lx ly j = ly
legal-++ (x ∷ [])      [] lx ly j = lx
legal-++ (x ∷ [])      (y ∷ ys) lx ly j = lcons j ly
legal-++ (x ∷ x′ ∷ xs) ys (lcons s lx) ly j =
  lcons s (legal-++ (x′ ∷ xs) ys lx ly j)

------------------------------------------------------------------------
-- Beat pieces
------------------------------------------------------------------------

-- Sequential composition of beat pieces given by legal streams.
catPiece :
  ∀ n L p q → LegalStream p → LegalStream q → Join L p q →
  Piece (BeatTime n) Evolution
catPiece n L p q lp lq j =
  streamPiece {P = BeatPoset n} (beatIdx n) (beatIdx-mono n)
    (cat L p q) (cat-legal L p q lp lq j)
```
