# Sampling Pieces

Exporters need finite data, but a `Piece` is a functor out of an
unbounded time category. This module defines the finite time categories
`FinBeatTime m n` (`m` measures of `n` beats) and
`FinSubBeatTime m n s` (each beat split into `s` steps), their embeddings
into the unbounded `BeatTime n` / `SubBeatTime n s`, and sampling of the
object part of a functor on those grids.

Restriction is functor pre-composition (`reindexTime`); sampling keeps
only `F₀`, forgetting the morphism part.

```agda
module Data.Musical.Sample where

open import Level using (Level; 0ℓ; lift)
open import Data.Nat using (ℕ)
open import Data.Fin using (Fin; toℕ)
open import Data.Fin.Properties as Fin using ()
open import Data.Vec using (toList; allFin)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Product.Relation.Binary.Lex.NonStrict using (×-poset)
open import Data.List using (List; map; concatMap)
open import Data.Unit using (tt)
open import Function using (_∘_)
open import Relation.Binary using (Poset)
open import Relation.Binary.PropositionalEquality using (cong)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)

open import Data.Musical.Time using (TimeCat; BeatTime; SubBeatTime)
open import Data.Musical.Piece using (Piece; reindexTime)

FinBeatPoset : ℕ → ℕ → Poset 0ℓ 0ℓ 0ℓ
FinBeatPoset m n = ×-poset (Fin.≤-poset m) (Fin.≤-poset n)

FinBeatTime : ℕ → ℕ → Category 0ℓ 0ℓ 0ℓ
FinBeatTime m n = TimeCat (FinBeatPoset m n)

embedFinBeat : ∀ m n → Functor (FinBeatTime m n) (BeatTime n)
embedFinBeat m n = record
  { F₀           = λ { (i , j) → toℕ i , j }
  ; F₁           = λ { (inj₁ (i≤i′ , i≢i′)) → inj₁ (i≤i′ , i≢i′ ∘ Fin.toℕ-injective)
                     ; (inj₂ (i≡i′ , j≤j′)) → inj₂ (cong toℕ i≡i′ , j≤j′)
                     }
  ; identity     = lift tt
  ; homomorphism = lift tt
  ; F-resp-≈     = λ _ → lift tt
  }

FinSubBeatPoset : ℕ → ℕ → ℕ → Poset 0ℓ 0ℓ 0ℓ
FinSubBeatPoset m n s =
  ×-poset (Fin.≤-poset m) (×-poset (Fin.≤-poset n) (Fin.≤-poset s))

FinSubBeatTime : ℕ → ℕ → ℕ → Category 0ℓ 0ℓ 0ℓ
FinSubBeatTime m n s = TimeCat (FinSubBeatPoset m n s)

embedFinSubBeat : ∀ m n s → Functor (FinSubBeatTime m n s) (SubBeatTime n s)
embedFinSubBeat m n s = record
  { F₀           = λ { (i , js) → toℕ i , js }
  ; F₁           = λ { (inj₁ (i≤i′ , i≢i′)) → inj₁ (i≤i′ , i≢i′ ∘ Fin.toℕ-injective)
                     ; (inj₂ (i≡i′ , js≤))  → inj₂ (cong toℕ i≡i′ , js≤)
                     }
  ; identity     = lift tt
  ; homomorphism = lift tt
  ; F-resp-≈     = λ _ → lift tt
  }

private
  variable
    c ℓ e : Level

-- Restrict a piece to its first `m` measures.
takeMeasures :
  ∀ m {n} {M : Category c ℓ e} →
  Piece (BeatTime n) M → Piece (FinBeatTime m n) M
takeMeasures m {n} = reindexTime (embedFinBeat m n)

takeSubMeasures :
  ∀ m {n s} {M : Category c ℓ e} →
  Piece (SubBeatTime n s) M → Piece (FinSubBeatTime m n s) M
takeSubMeasures m {n} {s} = reindexTime (embedFinSubBeat m n s)

-- Objects at every beat, in time order.
sampleBeats :
  ∀ m n {M : Category c ℓ e} →
  Piece (FinBeatTime m n) M → List (Category.Obj M)
sampleBeats m n p =
  concatMap (λ i → map (λ j → Functor.F₀ p (i , j)) (toList (allFin n)))
            (toList (allFin m))

-- Objects at every sub-beat step, in time order.
sampleSubBeats :
  ∀ m n s {M : Category c ℓ e} →
  Piece (FinSubBeatTime m n s) M → List (Category.Obj M)
sampleSubBeats m n s p =
  concatMap (λ i →
    concatMap (λ j → map (λ k → Functor.F₀ p (i , (j , k))) (toList (allFin s)))
              (toList (allFin n)))
    (toList (allFin m))
```
