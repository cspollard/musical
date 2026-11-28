# Two Equalities on Pitches

The datatype `Pitch` carries more than one meaningful equivalence, and
both are first-class here:

- `spelling`: the *notated* identity. `C♯` and `D♭` are different pitches
  (this is `Data.Musical.Pitch.setoid`).
- `tempered`: *well-tempered* identity. Two pitches are equivalent when
  they have the same semitone number, so `C♯ ≈ D♭`.

Every spelling equivalence is a tempered one (`spelling⊑tempered`), but
not conversely, so there is a morphism of setoids `spelling ⊑ tempered`
(the identity function on `Pitch`) and none back. Code that needs a notion
of "same pitch" is parametrised by a `PitchEq`, a decidable equivalence on
`Pitch`; MIDI is naturally tempered, whereas MusicXML ties require
spelling.

```agda
module Data.Musical.Pitch.Equality where

open import Level using (0ℓ; suc)
open import Data.Integer using (ℤ; _≟_)
open import Relation.Binary using (Setoid; IsDecEquivalence; Rel)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)

open import Data.Musical.Pitch as Pitch using (Pitch)
open import Data.Musical.Pitch.Solfege as Solfege using ()
open import Data.Musical.Pitch.Octave as Octave using ()
open import Data.Musical.Pitch.Accidental as Accidental using ()
open import Data.Musical.Pitch.Interval using (semitones; semitones-cong)

-- A decidable equivalence relation on `Pitch`.
record PitchEq : Set₁ where
  field
    _≈_              : Rel Pitch 0ℓ
    isDecEquivalence : IsDecEquivalence _≈_

  open IsDecEquivalence isDecEquivalence public

  setoid : Setoid 0ℓ 0ℓ
  setoid = record { Carrier = Pitch ; _≈_ = _≈_ ; isEquivalence = isEquivalence }

-- `E ⊑ F`: E refines F. This is a morphism of setoids whose underlying
-- function is the identity on `Pitch`.
record _⊑_ (E F : PitchEq) : Set where
  private
    module E = PitchEq E
    module F = PitchEq F
  field
    respects : ∀ {p q} → p E.≈ q → p F.≈ q

-- Spelling: C♯ ≉ D♭.
spelling : PitchEq
spelling = record
  { _≈_              = Pitch._≈_
  ; isDecEquivalence = record
      { isEquivalence = Setoid.isEquivalence Pitch.setoid
      ; _≟_           = Octave.dec (Accidental.dec Solfege._≟_)
      }
  }

-- Well-tempered: C♯ ≈ D♭.
tempered : PitchEq
tempered = record
  { _≈_              = λ p q → semitones p ≡ semitones q
  ; isDecEquivalence = record
      { isEquivalence = record { refl = ≡.refl ; sym = ≡.sym ; trans = ≡.trans }
      ; _≟_           = λ p q → semitones p ≟ semitones q
      }
  }

spelling⊑tempered : spelling ⊑ tempered
spelling⊑tempered = record { respects = λ {p} {q} → semitones-cong {p} {q} }
```
