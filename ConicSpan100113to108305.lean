import ConicBand6257x32
import ConicBand6289x32
import ConicBand6321x32
import ConicBand6353x32
import ConicBand6385x32
import ConicBand6417x32
import ConicBand6449x32
import ConicBand6481x32
import ConicBand6513x32
import ConicBand6545x32
import ConicBand6577x32
import ConicBand6609x32
import ConicBand6641x32
import ConicBand6673x32
import ConicBand6705x32
import ConicBand6737x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan100113to108305 {b:ℕ} (lo:100113≤b) (hi:b<108305) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h100625 : b<100625
  · exact PrimeQuartic191889.AllSmall.conicRange6257 (by omega) h100625 mod sq allowed size
  by_cases h101137 : b<101137
  · exact PrimeQuartic191889.AllSmall.conicRange6289 (by omega) h101137 mod sq allowed size
  by_cases h101649 : b<101649
  · exact PrimeQuartic191889.AllSmall.conicRange6321 (by omega) h101649 mod sq allowed size
  by_cases h102161 : b<102161
  · exact PrimeQuartic191889.AllSmall.conicRange6353 (by omega) h102161 mod sq allowed size
  by_cases h102673 : b<102673
  · exact PrimeQuartic191889.AllSmall.conicRange6385 (by omega) h102673 mod sq allowed size
  by_cases h103185 : b<103185
  · exact PrimeQuartic191889.AllSmall.conicRange6417 (by omega) h103185 mod sq allowed size
  by_cases h103697 : b<103697
  · exact PrimeQuartic191889.AllSmall.conicRange6449 (by omega) h103697 mod sq allowed size
  by_cases h104209 : b<104209
  · exact PrimeQuartic191889.AllSmall.conicRange6481 (by omega) h104209 mod sq allowed size
  by_cases h104721 : b<104721
  · exact PrimeQuartic191889.AllSmall.conicRange6513 (by omega) h104721 mod sq allowed size
  by_cases h105233 : b<105233
  · exact PrimeQuartic191889.AllSmall.conicRange6545 (by omega) h105233 mod sq allowed size
  by_cases h105745 : b<105745
  · exact PrimeQuartic191889.AllSmall.conicRange6577 (by omega) h105745 mod sq allowed size
  by_cases h106257 : b<106257
  · exact PrimeQuartic191889.AllSmall.conicRange6609 (by omega) h106257 mod sq allowed size
  by_cases h106769 : b<106769
  · exact PrimeQuartic191889.AllSmall.conicRange6641 (by omega) h106769 mod sq allowed size
  by_cases h107281 : b<107281
  · exact PrimeQuartic191889.AllSmall.conicRange6673 (by omega) h107281 mod sq allowed size
  by_cases h107793 : b<107793
  · exact PrimeQuartic191889.AllSmall.conicRange6705 (by omega) h107793 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange6737 (by omega) hi mod sq allowed size
end PowerfulEuclid
