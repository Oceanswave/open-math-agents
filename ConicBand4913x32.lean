import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve78721a0 : Chart := ⟨78721,11251944,19005985,1117227185631,3071155604,3730161669948780,-139081438334,-382322185,-1809,840028267139876945,-15506,7200374964218315041,282072,19,11⟩
private def box78721a0 := curve78721a0.asBox
private theorem pass78721a0 : window curve78721a0 box78721a0 qs29 0 12=true := by decide +kernel
private theorem no78721a0 {u v:ℤ} : ¬ Parameters curve78721a0 u v := by
  apply misses (b:=box78721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78721a0
private def shape78721o0 : Shape 78721:=primeShape curve78721a0 (by
  constructor
  · change Nat.Prime 78721;norm_num
  · decide +kernel) no78721a0
theorem viaConic78721 : PowerfulEuclid.Cube.Primitive.SquareGoal 78721:=squareGoal (by decide +kernel) (clearNorm 78721 78721 (by norm_num) (by decide) (by decide) [shape78721o0] (by decide +kernel))
private def curve78737a0 : Chart := ⟨78737,20612423,7953568,261792608,20612423,1148078664109,-37012247,-2914185,-13,2110100160615,-343,55674181160842,282029,20,8⟩
private def box78737a0 := curve78737a0.asBox
private theorem pass78737a0 : window curve78737a0 box78737a0 qs29 0 9=true := by decide +kernel
private theorem no78737a0 {u v:ℤ} : ¬ Parameters curve78737a0 u v := by
  apply misses (b:=box78737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78737a0
private def shape78737o0 : Shape 78737:=primeShape curve78737a0 (by
  constructor
  · change Nat.Prime 78737;norm_num
  · decide +kernel) no78737a0
theorem viaConic78737 : PowerfulEuclid.Cube.Primitive.SquareGoal 78737:=squareGoal (by decide +kernel) (clearNorm 78737 78737 (by norm_num) (by decide) (by decide) [shape78737o0] (by decide +kernel))
private def curve78929a0 : Chart := ⟨78929,21507640,5397433,25673652202861411,11888687830572340,88553291607871867840,-12646170593682222,-5856057145764989,-767830,33492006583663811170904321,1764589,-76969676107290338864403429,281514,19,13⟩
private def box78929a0 := curve78929a0.asBox
private theorem pass78929a0 : window curve78929a0 box78929a0 qs29 0 14=true := by decide +kernel
private theorem no78929a0 {u v:ℤ} : ¬ Parameters curve78929a0 u v := by
  apply misses (b:=box78929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78929a0
private def shape78929o0 : Shape 78929:=primeShape curve78929a0 (by
  constructor
  · change Nat.Prime 78929;norm_num
  · decide +kernel) no78929a0
theorem viaConic78929 : PowerfulEuclid.Cube.Primitive.SquareGoal 78929:=squareGoal (by decide +kernel) (clearNorm 78929 78929 (by norm_num) (by decide) (by decide) [shape78929o0] (by decide +kernel))
private def curve78977a0 : Chart := ⟨78977,22174553,947468,36274631958636798020886833,4185113950541188372460443,168826223179080735884897642056,3711810018036685744529877,428242742916244184505464,-78782121540,-1360975482378765472260442426301987345461,33397570141,576949100181925989153898022230296562000,281386,12,11⟩
private def box78977a0 := curve78977a0.asBox
private theorem pass78977a0 : window curve78977a0 box78977a0 qs29 0 12=true := by decide +kernel
private theorem no78977a0 {u v:ℤ} : ¬ Parameters curve78977a0 u v := by
  apply misses (b:=box78977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass78977a0
private def shape78977o0 : Shape 78977:=primeShape curve78977a0 (by
  constructor
  · change Nat.Prime 78977;norm_num
  · decide +kernel) no78977a0
theorem viaConic78977 : PowerfulEuclid.Cube.Primitive.SquareGoal 78977:=squareGoal (by decide +kernel) (clearNorm 78977 78977 (by norm_num) (by decide) (by decide) [shape78977o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,19,3,7,13,3,0,0,3,227,5,3,269,31,3,5,11,3,23,0,3,281,0,3,7,5,3,11,107,3,5]
private def accepted : List ℕ:=[78721,78737,78929,78977]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4913+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4913 {b : ℕ} (lo : 78609≤b) (hi : b<79121) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4913,by omega⟩
  have eq : 16*(4913+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic78721
  · exact viaConic78737
  · exact viaConic78929
  · exact viaConic78977
#print axioms conicRange4913
end PrimeQuartic191889.AllSmall
