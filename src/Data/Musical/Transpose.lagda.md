# Transposition

Transposition by `n` semitones, as a structure-preserving map.

**Pitch level.** `fromSemitones : ℤ → Pitch` spells a semitone number
canonically (naturals and sharps), and `transposeP n p` is
`fromSemitones (semitones p + n)`. Because the result depends only on the
semitone number:

- `transposeP a (transposeP b p) ≡ transposeP (b + a) p` (an action of
  `ℤ`, on the nose);
- but `transposeP 0 p` is `p` only up to the *tempered* equality: it
  re-spells D♭ as C♯. So transposition is an action of `ℤ` on the
  tempered setoid, not on spelled pitches. This is exactly the
  distinction between the two setoids in `Data.Musical.Pitch.Equality`.

**Category level.** For any `E ⊑ tempered`, `transposeEvo E n` is an
endofunctor of `Evolution E`: a legal step stays a legal step. Hence
`mapMusic` turns it into a transposition of pieces, and
`transpose-reindex` shows that transposing commutes with reindexing the
time axis (as a natural isomorphism of functors between functor
categories).

```agda
module Data.Musical.Transpose where

open import Level using (0ℓ)
open import Data.Unit using (tt)
open import Data.Empty using (⊥-elim)
open import Data.Integer using (ℤ; +_; _+_; _*_)
open import Data.Integer.Properties using (+-assoc; +-comm; +-identityʳ; *-comm)
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_; n%ℕd<d; a≡a%ℕn+[a/ℕn]*n)
open import Data.List using (List)
import Data.List
open import Data.List.Properties using (map-++)
open import Data.Nat as ℕ using (ℕ; zero; suc; NonZero; _<_; _≤_)
open import Data.Nat.Properties using (<⇒≱; m≤m+n)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)
open import Categories.Functor.Construction.PathsOf using (⇒toPathF)
open import Data.Quiver.Morphism using (Morphism)
open import Categories.Functor using (_∘F_)
open import Categories.NaturalTransformation.NaturalIsomorphism using (NaturalIsomorphism)

open import Data.Musical.Piece using (Piece; mapMusic; postcompose; precompose; postcompose-precompose)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Pitch.Solfege using (Solfege; Do; Re; Mi; Fa; Sol; La; Ti)
open import Data.Musical.Pitch.Octave using (octave)
open import Data.Musical.Pitch.Accidental using (Accidental; natural; sharp)
open import Data.Musical.Pitch.Interval
  using (semitones; accidentalNoteSemitones)
open import Data.Musical.Pitch.Equality using (PitchEq; _⊑_; tempered)
open import Data.Musical.Sound using (Snd; Sound; mapSnd; rest; attack; sustain)
import Data.Musical.Evolution

private
  instance
    12≢0 : NonZero 12
    12≢0 = _

------------------------------------------------------------------------
-- Canonical spelling of a semitone number
------------------------------------------------------------------------

spellℕ : ℕ → Accidental Solfege
spellℕ 0  = natural Do
spellℕ 1  = sharp   Do
spellℕ 2  = natural Re
spellℕ 3  = sharp   Re
spellℕ 4  = natural Mi
spellℕ 5  = natural Fa
spellℕ 6  = sharp   Fa
spellℕ 7  = natural Sol
spellℕ 8  = sharp   Sol
spellℕ 9  = natural La
spellℕ 10 = sharp   La
spellℕ _  = natural Ti

spell-ok : ∀ r → r < 12 → accidentalNoteSemitones (spellℕ r) ≡ + r
spell-ok 0  _ = refl
spell-ok 1  _ = refl
spell-ok 2  _ = refl
spell-ok 3  _ = refl
spell-ok 4  _ = refl
spell-ok 5  _ = refl
spell-ok 6  _ = refl
spell-ok 7  _ = refl
spell-ok 8  _ = refl
spell-ok 9  _ = refl
spell-ok 10 _ = refl
spell-ok 11 _ = refl
spell-ok (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc r))))))))))))
  p = ⊥-elim (<⇒≱ p (m≤m+n 12 r))

fromSemitones : ℤ → Pitch
fromSemitones k = octave (k /ℕ 12) (spellℕ (k %ℕ 12))

semitones-from : ∀ k → semitones (fromSemitones k) ≡ k
semitones-from k =
  trans (cong (_+_ ((+ 12) * (k /ℕ 12))) (spell-ok (k %ℕ 12) (n%ℕd<d k 12)))
  (trans (+-comm ((+ 12) * (k /ℕ 12)) (+ (k %ℕ 12)))
  (trans (cong (_+_ (+ (k %ℕ 12))) (*-comm (+ 12) (k /ℕ 12)))
         (sym (a≡a%ℕn+[a/ℕn]*n k 12))))

------------------------------------------------------------------------
-- Transposing pitches
------------------------------------------------------------------------

transposeP : ℤ → Pitch → Pitch
transposeP n p = fromSemitones (semitones p + n)

transposeP-semitones : ∀ n p → semitones (transposeP n p) ≡ semitones p + n
transposeP-semitones n p = semitones-from (semitones p + n)

-- Transposition by `a` then `b` is transposition by `a + b`, on the nose.
transposeP-+ : ∀ a b p → transposeP b (transposeP a p) ≡ transposeP (a + b) p
transposeP-+ a b p =
  cong fromSemitones
    (trans (cong (_+ b) (transposeP-semitones a p))
           (+-assoc (semitones p) a b))

-- Transposition by 0 is the identity only up to the tempered equality.
transposeP-0 : ∀ p → semitones (transposeP (+ 0) p) ≡ semitones p
transposeP-0 p =
  trans (transposeP-semitones (+ 0) p) (+-identityʳ (semitones p))

-- Transposition respects the tempered equality, hence every `E ⊑ tempered`.
transposeP-resp :
  ∀ (E : PitchEq) → E ⊑ tempered → ∀ n {p q} →
  PitchEq._≈_ E p q → PitchEq._≈_ E (transposeP n p) (transposeP n q)
transposeP-resp E E⊑T n {p} {q} eq =
  PitchEq.reflexive E
    (cong fromSemitones (cong (_+ n) (_⊑_.respects E⊑T eq)))

------------------------------------------------------------------------
-- Transposing sounds and legal histories
------------------------------------------------------------------------

transposeSound : ℤ → Sound → Sound
transposeSound n = mapSnd (transposeP n)

transposeSound-+ :
  ∀ a b s → transposeSound b (transposeSound a s) ≡ transposeSound (a + b) s
transposeSound-+ a b rest        = refl
transposeSound-+ a b (attack p)  = cong attack  (transposeP-+ a b p)
transposeSound-+ a b (sustain p) = cong sustain (transposeP-+ a b p)

module _ (E : PitchEq) (E⊑T : E ⊑ tempered) (n : ℤ) where
  private module Ev = Data.Musical.Evolution E

  transposeStep : ∀ {x y} → Ev.Step x y →
                  Ev.Step (transposeSound n x) (transposeSound n y)
  transposeStep Ev.toRest           = Ev.toRest
  transposeStep (Ev.toAttack q)     = Ev.toAttack (transposeP n q)
  transposeStep (Ev.holdAttack e)   = Ev.holdAttack (transposeP-resp E E⊑T n e)
  transposeStep (Ev.holdSustain e)  = Ev.holdSustain (transposeP-resp E E⊑T n e)

  transposeQuiver : Morphism Ev.SoundQuiver Ev.SoundQuiver
  transposeQuiver = record
    { F₀       = transposeSound n
    ; F₁       = transposeStep
    ; F-resp-≈ = λ _ → tt
    }

  -- Transposition is an endofunctor of `Evolution E`.
  transposeEvo : Functor Ev.Evolution Ev.Evolution
  transposeEvo = ⇒toPathF transposeQuiver

  -- Legal streams stay legal.
  transposeLegal : ∀ {xs} → Ev.Legal xs → Ev.Legal (Data.List.map (transposeSound n) xs)
  transposeLegal Ev.lnil         = Ev.lnil
  transposeLegal (Ev.lone x)     = Ev.lone _
  transposeLegal (Ev.lcons s l)  = Ev.lcons (transposeStep s) (transposeLegal l)

  -- Transposing a piece is post-composition with that endofunctor.
  transposePiece :
    ∀ {t₁ t₂ t₃} {Time : Category t₁ t₂ t₃} →
    Piece Time Ev.Evolution → Piece Time Ev.Evolution
  transposePiece = mapMusic transposeEvo

  -- Transposing commutes with reindexing the time axis (for instance
  -- with restriction to a finite grid before export), naturally in the
  -- piece.
  transpose-reindex :
    ∀ {s₁ s₂ s₃ t₁ t₂ t₃} {Time′ : Category s₁ s₂ s₃} {Time : Category t₁ t₂ t₃}
    (τ : Functor Time′ Time) →
    NaturalIsomorphism
      (postcompose {Time = Time′} transposeEvo ∘F precompose τ)
      (precompose τ ∘F postcompose {Time = Time} transposeEvo)
  transpose-reindex = postcompose-precompose transposeEvo

------------------------------------------------------------------------
-- Polyphony: transposition distributes over `∥`
------------------------------------------------------------------------

-- A chord is a list of sounds; transposing each voice commutes with
-- parallel composition (list concatenation) and with the unit.
transposeChord : ℤ → List Sound → List Sound
transposeChord n = Data.List.map (transposeSound n)

transposeChord-++ :
  ∀ n xs ys → transposeChord n (xs Data.List.++ ys)
            ≡ transposeChord n xs Data.List.++ transposeChord n ys
transposeChord-++ n = map-++ (transposeSound n)
```
