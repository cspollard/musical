# Polyphony via Monoidal Categories

Parallel composition of musical pieces over an arbitrary `Time` category
and any `Monoidal` `Music` category:

- Given `M : Monoidal Music`, `parallel M p q` (`_∥_`) combines two pieces
  pointwise via `M.⊗ ∘F ⟨ p , q ⟩`, and `silence M` is the monoidal unit
  piece.
- `PolyMusic` has `List Sound` as objects (simultaneous voices at each
  instant) and forms a `Monoidal` category under list concatenation
  `_++_` and `[]`.
- `embedVoice` lifts any monophonic `SoundInterval zero` piece into
  `PolyMusic`.

**Voice identity.** A voice is identified by its position in the
`List Sound` at each instant, and `_∥_` concatenates. Voices therefore
keep a stable index only if every piece being combined contributes the
same number of voices at every instant. Pieces built with `liftVoice`
always contribute exactly one, which is safe. The monoidal unit
`silence` contributes none and can shift later voices if it is mixed in
mid-piece; use `restVoice` (a voice that is always resting) for a
placeholder that keeps indices stable.

```agda
module Data.Musical.Polyphony where

open import Level using (Level; 0ℓ)
open import Data.Unit using (⊤; tt)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Nat using (ℕ; zero; suc; _⊔_)
open import Data.List using (List; []; _∷_; _++_; map; foldr; length; upTo)

open import Categories.Category using (Category)
open import Categories.Category.Product using (Product)
open import Categories.Category.Monoidal.Core using (Monoidal)
open import Categories.Functor using (Functor; _∘F_)
open import Categories.Functor.Bifunctor using (Bifunctor)
open import Categories.Morphism using (_≅_)

open import Data.Musical.Pitch using (Pitch)
open import Data.Musical.Piece using (Piece; mapMusic)
open import Data.Musical.Music using (Sound; rest; SoundInterval)

------------------------------------------------------------------------
-- Generic pointwise parallel composition for any Monoidal Music
------------------------------------------------------------------------

private
  variable
    t₁ t₂ t₃ m₁ m₂ m₃ : Level

⟨_,_⟩F :
  {C : Category t₁ t₂ t₃}
  {D : Category m₁ m₂ m₃}
  {E : Category m₁ m₂ m₃} →
  Functor C D → Functor C E → Functor C (Product D E)
⟨ F , G ⟩F = record
  { F₀           = λ x → F.₀ x , G.₀ x
  ; F₁           = λ f → F.₁ f , G.₁ f
  ; identity     = F.identity , G.identity
  ; homomorphism = F.homomorphism , G.homomorphism
  ; F-resp-≈     = λ eq → F.F-resp-≈ eq , G.F-resp-≈ eq
  }
  where
    module F = Functor F
    module G = Functor G

parallel :
  {Time : Category t₁ t₂ t₃}
  {Music : Category m₁ m₂ m₃} →
  Monoidal Music →
  Piece Time Music → Piece Time Music → Piece Time Music
parallel M p q = Monoidal.⊗ M ∘F ⟨ p , q ⟩F

silence :
  {Time : Category t₁ t₂ t₃}
  {Music : Category m₁ m₂ m₃} →
  Monoidal Music →
  Piece Time Music
silence {Music = Music} M = record
  { F₀           = λ _ → Monoidal.unit M
  ; F₁           = λ _ → Category.id Music
  ; identity     = Category.Equiv.refl Music
  ; homomorphism = Category.Equiv.sym Music (Category.identity² Music)
  ; F-resp-≈     = λ _ → Category.Equiv.refl Music
  }

------------------------------------------------------------------------
-- PolyMusic: List Sound as a Monoidal category
------------------------------------------------------------------------

PolyMusic : Category 0ℓ 0ℓ 0ℓ
PolyMusic = record
  { Obj       = List Sound
  ; _⇒_       = λ _ _ → ⊤
  ; _≈_       = λ _ _ → ⊤
  ; id        = tt
  ; _∘_       = λ _ _ → tt
  ; assoc     = tt
  ; sym-assoc = tt
  ; identityˡ = tt
  ; identityʳ = tt
  ; identity² = tt
  ; equiv     = record
      { refl  = tt
      ; sym   = λ _ → tt
      ; trans = λ _ _ → tt
      }
  ; ∘-resp-≈  = λ _ _ → tt
  }

polyTensor : Bifunctor PolyMusic PolyMusic PolyMusic
polyTensor = record
  { F₀           = λ { (xs , ys) → xs ++ ys }
  ; F₁           = λ _ → tt
  ; identity     = tt
  ; homomorphism = tt
  ; F-resp-≈     = λ _ → tt
  }

private
  polyIso : ∀ {xs ys} → _≅_ PolyMusic xs ys
  polyIso = record
    { from = tt
    ; to   = tt
    ; iso  = record
        { isoˡ = tt
        ; isoʳ = tt
        }
    }

polyMonoidal : Monoidal PolyMusic
polyMonoidal = record
  { ⊗                    = polyTensor
  ; unit                 = []
  ; unitorˡ              = polyIso
  ; unitorʳ              = polyIso
  ; associator           = polyIso
  ; unitorˡ-commute-from = tt
  ; unitorˡ-commute-to   = tt
  ; unitorʳ-commute-from = tt
  ; unitorʳ-commute-to   = tt
  ; assoc-commute-from   = tt
  ; assoc-commute-to     = tt
  ; triangle             = tt
  ; pentagon             = tt
  }

embedVoice : ∀ {zero} → Functor (SoundInterval zero) PolyMusic
embedVoice = record
  { F₀           = λ s → s ∷ []
  ; F₁           = λ _ → tt
  ; identity     = tt
  ; homomorphism = tt
  ; F-resp-≈     = λ _ → tt
  }

liftVoice :
  {Time : Category t₁ t₂ t₃} {zero : Pitch} →
  Piece Time (SoundInterval zero) → Piece Time PolyMusic
liftVoice = mapMusic embedVoice

restVoice :
  {Time : Category t₁ t₂ t₃} →
  Piece Time PolyMusic
restVoice {Time = Time} = record
  { F₀           = λ _ → rest ∷ []
  ; F₁           = λ _ → tt
  ; identity     = tt
  ; homomorphism = tt
  ; F-resp-≈     = λ _ → tt
  }

------------------------------------------------------------------------
-- Splitting sampled chords into per-voice streams
------------------------------------------------------------------------

nthSound : ℕ → List Sound → Sound
nthSound _       []       = rest
nthSound zero    (x ∷ _)  = x
nthSound (suc k) (_ ∷ xs) = nthSound k xs

voiceCount : List (List Sound) → ℕ
voiceCount = foldr (λ xs acc → length xs ⊔ acc) 0

-- Transpose a time-ordered list of chords into one stream per voice,
-- padding with rests where a chord has fewer voices.
splitVoices : List (List Sound) → List (List Sound)
splitVoices chords =
  map (λ v → map (nthSound v) chords) (upTo (voiceCount chords))

_∥_ :
  {Time : Category t₁ t₂ t₃} →
  Piece Time PolyMusic → Piece Time PolyMusic → Piece Time PolyMusic
_∥_ = parallel polyMonoidal
```
