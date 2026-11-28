# Change of equality as a functor of articulation categories

A function on pitches that respects the two equalities induces a functor
`Art S → Art T`. With `E ⊑ F` this is the functor induced by the
refinement `spelling ⊑ tempered`.

```agda
open import Level using (0ℓ)
open import Relation.Binary using (Setoid)

module Data.Musical.Articulation.Map
  (S T : Setoid 0ℓ 0ℓ)
  (let module SS = Setoid S) (let module TT = Setoid T)
  (f : SS.Carrier → TT.Carrier)
  (resp : ∀ {p q} → p SS.≈ q → f p TT.≈ f q) where

open import Data.Maybe using (Maybe; just; nothing; map)
open import Categories.Functor using (Functor)

import Data.Musical.Articulation as Art
module AS = Art S
module AT = Art T

mapH : ∀ {x y : Maybe SS.Carrier} → AS.Hom x y → AT.Hom (map f x) (map f y)
mapH AS.hrest     = AT.hrest
mapH AS.hend      = AT.hend
mapH AS.hbegin    = AT.hbegin
mapH (AS.hold e)  = AT.hold (resp e)
mapH AS.strike    = AT.strike

mapH-id : ∀ x → mapH (AS.idH x) AT.≐ AT.idH (map f x)
mapH-id nothing  = AT.≐rest
mapH-id (just _) = AT.≐hold

mapH-∘ : ∀ {x y z} (g : AS.Hom y z) (k : AS.Hom x y) →
         mapH (g AS.∘H k) AT.≐ mapH g AT.∘H mapH k
mapH-∘ AS.hrest AS.hrest = AT.≐rest
mapH-∘ AS.hrest AS.hend = AT.≐end
mapH-∘ AS.hend AS.hbegin = AT.≐rest
mapH-∘ AS.hend (AS.hold _) = AT.≐end
mapH-∘ AS.hend AS.strike = AT.≐end
mapH-∘ AS.hbegin AS.hrest = AT.≐begin
mapH-∘ AS.hbegin AS.hend = AT.≐strike
mapH-∘ (AS.hold _) AS.hbegin = AT.≐begin
mapH-∘ (AS.hold _) (AS.hold _) = AT.≐hold
mapH-∘ (AS.hold _) AS.strike = AT.≐strike
mapH-∘ AS.strike AS.hbegin = AT.≐begin
mapH-∘ AS.strike (AS.hold _) = AT.≐strike
mapH-∘ AS.strike AS.strike = AT.≐strike

mapH-resp : ∀ {x y} {g h : AS.Hom x y} → g AS.≐ h → mapH g AT.≐ mapH h
mapH-resp AS.≐rest   = AT.≐rest
mapH-resp AS.≐end    = AT.≐end
mapH-resp AS.≐begin  = AT.≐begin
mapH-resp AS.≐hold   = AT.≐hold
mapH-resp AS.≐strike = AT.≐strike

mapArt : Functor AS.Art AT.Art
mapArt = record
  { F₀           = map f
  ; F₁           = mapH
  ; identity     = mapH-id _
  ; homomorphism = mapH-∘ _ _
  ; F-resp-≈     = mapH-resp
  }
```
