{-# OPTIONS --guardedness #-}
-- Writes the Mary Had a Little Lamb example files into the current
-- directory: MusicXML directly, MIDI as hex (converted to binary by the
-- Makefile with `xxd -r -p`).
module Main where

open import Level using (0ℓ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.String using (String)
open import Data.Unit.Polymorphic using (⊤)
open import IO using (IO; run; putStrLn; _>>_; writeFile)

open import Data.Musical.Examples.MaryHadALittleLamb
open import Data.Musical.Examples.PeterAndTheWolf

writeMaybe : String → Maybe String → IO {0ℓ} ⊤
writeMaybe path (just s) = writeFile path s
writeMaybe path nothing  = putStrLn (Data.String._++_ "export failed: " path)
  where import Data.String

main = run (
  writeFile "mary.musicxml" maryMusicXML >>
  writeFile "mary-duet.musicxml" maryDuetMusicXML >>
  writeFile "peter.musicxml" peterMusicXML >>
  writeMaybe "mary.hex" maryMidiHex >>
  writeMaybe "mary-duet.hex" maryDuetMidiHex >>
  writeMaybe "peter.hex" peterMidiHex)
