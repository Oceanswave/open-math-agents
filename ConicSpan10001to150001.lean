import ConicSpan10001to18193
import ConicSpan18193to26385
import ConicSpan26385to34577
import ConicSpan34577to42769
import ConicSpan42769to50961
import ConicSpan50961to59153
import ConicSpan59153to67345
import ConicSpan67345to75537
import ConicSpan75537to83729
import ConicSpan83729to91921
import ConicSpan91921to100113
import ConicSpan100113to108305
import ConicSpan108305to116497
import ConicSpan116497to124689
import ConicSpan124689to132881
import ConicSpan132881to141073
import ConicSpan141073to149265
import ConicSpan149265to150001
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan10001to150001 {b:ℕ} (lo:10001≤b) (hi:b<150001) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h18193 : b<18193
  · exact conicSpan10001to18193 (by omega) h18193 mod sq allowed size
  by_cases h26385 : b<26385
  · exact conicSpan18193to26385 (by omega) h26385 mod sq allowed size
  by_cases h34577 : b<34577
  · exact conicSpan26385to34577 (by omega) h34577 mod sq allowed size
  by_cases h42769 : b<42769
  · exact conicSpan34577to42769 (by omega) h42769 mod sq allowed size
  by_cases h50961 : b<50961
  · exact conicSpan42769to50961 (by omega) h50961 mod sq allowed size
  by_cases h59153 : b<59153
  · exact conicSpan50961to59153 (by omega) h59153 mod sq allowed size
  by_cases h67345 : b<67345
  · exact conicSpan59153to67345 (by omega) h67345 mod sq allowed size
  by_cases h75537 : b<75537
  · exact conicSpan67345to75537 (by omega) h75537 mod sq allowed size
  by_cases h83729 : b<83729
  · exact conicSpan75537to83729 (by omega) h83729 mod sq allowed size
  by_cases h91921 : b<91921
  · exact conicSpan83729to91921 (by omega) h91921 mod sq allowed size
  by_cases h100113 : b<100113
  · exact conicSpan91921to100113 (by omega) h100113 mod sq allowed size
  by_cases h108305 : b<108305
  · exact conicSpan100113to108305 (by omega) h108305 mod sq allowed size
  by_cases h116497 : b<116497
  · exact conicSpan108305to116497 (by omega) h116497 mod sq allowed size
  by_cases h124689 : b<124689
  · exact conicSpan116497to124689 (by omega) h124689 mod sq allowed size
  by_cases h132881 : b<132881
  · exact conicSpan124689to132881 (by omega) h132881 mod sq allowed size
  by_cases h141073 : b<141073
  · exact conicSpan132881to141073 (by omega) h141073 mod sq allowed size
  by_cases h149265 : b<149265
  · exact conicSpan141073to149265 (by omega) h149265 mod sq allowed size
  exact conicSpan149265to150001 (by omega) hi mod sq allowed size
end PowerfulEuclid
