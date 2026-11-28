# Change of Equality

If `E ⊑ F` (every `E`-equal pair of pitches is `F`-equal, for instance
`spelling ⊑ tempered`) then every legal `E`-history is a legal `F`-history.
This is a morphism of the generating quivers, and the free-category
construction (`⇒toPathF`, agda-categories' `PathsOf`) turns it into a
functor `Evolution E → Evolution F` that is the identity on objects.

Post-composing with it (`mapMusic`, or `postcompose` on functor
categories) converts a piece whose sustains are *spelled* identically
into one whose sustains are merely *tempered*-identical, which is the
direction MIDI export needs. There is no functor the other way.

```agda
open import Data.Musical.Pitch.Equality using (PitchEq; _⊑_)

module Data.Musical.Evolution.Change
  (E F : PitchEq) (E⊑F : E ⊑ F) where

open import Data.Unit using (tt)
open import Data.List using (List)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star)

open import Categories.Category using (Category)
open import Categories.Functor using (Functor)
open import Categories.Functor.Construction.PathsOf using (⇒toPathF)
open import Data.Quiver.Morphism using (Morphism)

open import Data.Musical.Sound using (Sound)
import Data.Musical.Evolution

private
  module EE = Data.Musical.Evolution E
  module EF = Data.Musical.Evolution F
  open _⊑_ E⊑F using (respects)

mapStep : ∀ {x y} → EE.Step x y → EF.Step x y
mapStep EE.toRest           = EF.toRest
mapStep (EE.toAttack q)     = EF.toAttack q
mapStep (EE.holdAttack e)   = EF.holdAttack (respects e)
mapStep (EE.holdSustain e)  = EF.holdSustain (respects e)

changeQuiver : Morphism EE.SoundQuiver EF.SoundQuiver
changeQuiver = record
  { F₀       = λ x → x
  ; F₁       = mapStep
  ; F-resp-≈ = λ _ → tt
  }

-- The change-of-equality functor.
change : Functor EE.Evolution EF.Evolution
change = ⇒toPathF changeQuiver

-- Legal streams stay legal.
changeLegal : ∀ {xs} → EE.Legal xs → EF.Legal xs
changeLegal EE.lnil         = EF.lnil
changeLegal (EE.lone x)     = EF.lone x
changeLegal (EE.lcons s l)  = EF.lcons (mapStep s) (changeLegal l)
```
