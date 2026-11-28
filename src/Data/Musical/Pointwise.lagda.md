# Pointwise Monoidal Structure on Pieces

If `Music` is monoidal then so is the functor category
`Pieces Time Music = [ Time , Music ]`, with the tensor, unit and
coherence isomorphisms all computed pointwise. This is what makes
parallel composition of pieces (`_∥_`, in `Data.Musical.Polyphony`) a
genuine monoidal product, and it holds for *any* `Time`:

- `⊗ᴾ : Bifunctor (Pieces T M) (Pieces T M) (Pieces T M)` sends
  `(p , q)` to `⊗ ∘F ⟨ p , q ⟩F` and a pair of natural transformations to
  their pointwise tensor;
- the unit is the constant piece at `unit`;
- unitors and the associator are the pointwise ones, natural because
  those of `Music` are;
- triangle and pentagon hold because they hold in `Music`.

```agda
open import Level using (Level)
open import Categories.Category using (Category)
open import Categories.Category.Monoidal.Core using (Monoidal)

module Data.Musical.Pointwise
  {t₁ t₂ t₃ m₁ m₂ m₃ : Level}
  (Time : Category t₁ t₂ t₃)
  {Music : Category m₁ m₂ m₃}
  (M : Monoidal Music)
  where

open import Data.Product using (_,_)

open import Categories.Category.Product using (Product)
open import Categories.Functor using (Functor; _∘F_)
open import Categories.Functor.Bifunctor using (Bifunctor)
open import Categories.Functor.Properties using ([_]-resp-square)
open import Categories.Functor.Construction.Constant using (const)
open import Categories.NaturalTransformation using (NaturalTransformation; ntHelper)

open import Data.Musical.Piece using (Pieces)

private
  module Mon = Monoidal M
  module ⊗ = Functor Mon.⊗

Fun : Category _ _ _
Fun = Pieces Time Music

open import Categories.Morphism Fun using (_≅_)

-- Pairing of two pieces into a piece of pairs.
⟨_,_⟩F :
  Functor Time Music → Functor Time Music → Functor Time (Product Music Music)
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

-- Pointwise tensor of two pieces.
_⊗ᴾ_ : Functor Time Music → Functor Time Music → Functor Time Music
p ⊗ᴾ q = Mon.⊗ ∘F ⟨ p , q ⟩F

-- The unit piece: constantly `unit`.
unitᴾ : Functor Time Music
unitᴾ = const Mon.unit

tensorᴾ : Bifunctor Fun Fun Fun
tensorᴾ = record
  { F₀           = λ { (p , q) → p ⊗ᴾ q }
  ; F₁           = λ { (α , β) →
      let module α = NaturalTransformation α
          module β = NaturalTransformation β
      in ntHelper record
           { η       = λ x → ⊗.F₁ (α.η x , β.η x)
           ; commute = λ f → [ Mon.⊗ ]-resp-square (α.commute f , β.commute f)
           } }
  ; identity     = ⊗.identity
  ; homomorphism = ⊗.homomorphism
  ; F-resp-≈     = λ { (e₁ , e₂) → ⊗.F-resp-≈ (e₁ , e₂) }
  }

unitorˡᴾ : ∀ {p} → (unitᴾ ⊗ᴾ p) ≅ p
unitorˡᴾ {p} = record
  { from = ntHelper record
      { η = λ x → Mon.unitorˡ.from {Functor.F₀ p x}
      ; commute = λ f → Mon.unitorˡ-commute-from }
  ; to = ntHelper record
      { η = λ x → Mon.unitorˡ.to {Functor.F₀ p x}
      ; commute = λ f → Mon.unitorˡ-commute-to }
  ; iso = record { isoˡ = Mon.unitorˡ.isoˡ ; isoʳ = Mon.unitorˡ.isoʳ }
  }

unitorʳᴾ : ∀ {p} → (p ⊗ᴾ unitᴾ) ≅ p
unitorʳᴾ {p} = record
  { from = ntHelper record
      { η = λ x → Mon.unitorʳ.from {Functor.F₀ p x}
      ; commute = λ f → Mon.unitorʳ-commute-from }
  ; to = ntHelper record
      { η = λ x → Mon.unitorʳ.to {Functor.F₀ p x}
      ; commute = λ f → Mon.unitorʳ-commute-to }
  ; iso = record { isoˡ = Mon.unitorʳ.isoˡ ; isoʳ = Mon.unitorʳ.isoʳ }
  }

associatorᴾ : ∀ {p q r} → ((p ⊗ᴾ q) ⊗ᴾ r) ≅ (p ⊗ᴾ (q ⊗ᴾ r))
associatorᴾ {p} {q} {r} = record
  { from = ntHelper record
      { η = λ x → Mon.associator.from {Functor.F₀ p x} {Functor.F₀ q x} {Functor.F₀ r x}
      ; commute = λ f → Mon.assoc-commute-from }
  ; to = ntHelper record
      { η = λ x → Mon.associator.to {Functor.F₀ p x} {Functor.F₀ q x} {Functor.F₀ r x}
      ; commute = λ f → Mon.assoc-commute-to }
  ; iso = record { isoˡ = Mon.associator.isoˡ ; isoʳ = Mon.associator.isoʳ }
  }

-- The monoidal structure on the category of pieces.
pieceMonoidal : Monoidal Fun
pieceMonoidal = record
  { ⊗                    = tensorᴾ
  ; unit                 = unitᴾ
  ; unitorˡ              = unitorˡᴾ
  ; unitorʳ              = unitorʳᴾ
  ; associator           = associatorᴾ
  ; unitorˡ-commute-from = Mon.unitorˡ-commute-from
  ; unitorˡ-commute-to   = Mon.unitorˡ-commute-to
  ; unitorʳ-commute-from = Mon.unitorʳ-commute-from
  ; unitorʳ-commute-to   = Mon.unitorʳ-commute-to
  ; assoc-commute-from   = Mon.assoc-commute-from
  ; assoc-commute-to     = Mon.assoc-commute-to
  ; triangle             = Mon.triangle
  ; pentagon             = Mon.pentagon
  }
```
