import SlicedRunGains
namespace FourthKernel.RunStatistics
open FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthWide PrimeFourthBand FullCountInput

def pairShapes (k B:ℕ):List Shape:=inputs.zipIdx.map fun (d,i)=>
  (List.range (min (i+1) 75+1)).map fun j=>
     (max (Compact.width k B (i+1) j) (Compact.width (k-1) B (i+1) j),
      if j=0 then 0 else d-(inputs[j-1]?.getD 0))

def pairGain (ss:List Shape) (k l a start len:ℕ):ℕ:=
  let row:=fastRow ss
  newStarts (clippedAt (field row k) (start-l) len) (clippedAt (field row (k-1)) (start-a) len)

theorem same_source_slice {ss tt:List Shape} {k s w v off len:ℕ}
    (first:SourceWord ss k s w) (second:SourceWord tt k s v) (u:off+len≤w) (e:off+len≤v):
    clippedAt (answerWord ss k w) off len=clippedAt (field (fastRow tt) k) off len:=by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hi:j<len
  · simp only [clippedAt,cap_bit,Nat.testBit_shiftRight,decide_eq_true hi,Bool.and_true,answerWord,
      decide_eq_true (show off+j<w by omega),first (off+j) (by omega),second (off+j) (by omega)]
  · simp [clippedAt,cap_bit,hi]

theorem joint_slice {ss tt uu:List Shape} {k l a w v u t start off len total:ℕ}
    (first:SourceWord ss k l w) (prior:SourceWord tt (k-1) a v)
    (first':SourceWord uu k l u) (prior':SourceWord uu (k-1) a t)
    (ord:a≤l) (pos:l+off=start) (fit:off+len≤total)
    (c:off+len≤w) (d:l-a+off+len≤v) (e:off+len≤u) (f:l-a+off+len≤t):
    populationAt (gainedWord (answerWord ss k w) (answerWord tt (k-1) v) (l-a) total) off len=
      ones len (pairGain uu k l a start len):=by
  rw [population_gains fit,same_source_slice first first' c e,same_source_slice prior prior' d f]
  simp only [pairGain,show start-l=off by omega,show start-a=l-a+off by omega]
#print axioms joint_slice
end FourthKernel.RunStatistics

