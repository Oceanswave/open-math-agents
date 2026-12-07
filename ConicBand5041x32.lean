import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve80657a0 : Chart := ⟨80657,22905452,241967,14501448133857403,14036992646015438,14321312044900355452,-4603270546930824,-4455836011579037,-1909,8678483912096868424996,789949,-3591178464052912056289767,276978,34,33⟩
private def box80657a0 := curve80657a0.asBox
private theorem pass80657a0 : window curve80657a0 box80657a0 qs29 0 34=true := by decide +kernel
private theorem no80657a0 {u v:ℤ} : ¬ Parameters curve80657a0 u v := by
  apply misses (b:=box80657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80657a0
private def shape80657o0 : Shape 80657:=primeShape curve80657a0 (by
  constructor
  · change Nat.Prime 80657;norm_num
  · decide +kernel) no80657a0
theorem viaConic80657 : PowerfulEuclid.Cube.Primitive.SquareGoal 80657:=squareGoal (by decide +kernel) (clearNorm 80657 80657 (by norm_num) (by decide) (by decide) [shape80657o0] (by decide +kernel))
private def curve80737a0 : Chart := ⟨80737,22837292,2176983,7401268003194,1977128920151,33136296425335396,-1532208424427,-409304674054,-31644,217073624524083456325,4019,-27569804606316881904,276773,14,11⟩
private def box80737a0 := curve80737a0.asBox
private theorem pass80737a0 : window curve80737a0 box80737a0 qs29 0 12=true := by decide +kernel
private theorem no80737a0 {u v:ℤ} : ¬ Parameters curve80737a0 u v := by
  apply misses (b:=box80737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80737a0
private def shape80737o0 : Shape 80737:=primeShape curve80737a0 (by
  constructor
  · change Nat.Prime 80737;norm_num
  · decide +kernel) no80737a0
theorem viaConic80737 : PowerfulEuclid.Cube.Primitive.SquareGoal 80737:=squareGoal (by decide +kernel) (clearNorm 80737 80737 (by norm_num) (by decide) (by decide) [shape80737o0] (by decide +kernel))
private def curve80833a0 : Chart := ⟨80833,21151044,8988551,11751999820,10744731,54026730963126,4147375269,3791902,-559,-10658155581431450,-1847,-35215766294998011,276526,30,5⟩
private def box80833a0 := curve80833a0.asBox
private theorem pass80833a0 : window curve80833a0 box80833a0 qs29 0 6=true := by decide +kernel
private theorem no80833a0 {u v:ℤ} : ¬ Parameters curve80833a0 u v := by
  apply misses (b:=box80833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80833a0
private def shape80833o0 : Shape 80833:=primeShape curve80833a0 (by
  constructor
  · change Nat.Prime 80833;norm_num
  · decide +kernel) no80833a0
theorem viaConic80833 : PowerfulEuclid.Cube.Primitive.SquareGoal 80833:=squareGoal (by decide +kernel) (clearNorm 80833 80833 (by norm_num) (by decide) (by decide) [shape80833o0] (by decide +kernel))
private def curve80849a0 : Chart := ⟨80849,11992732,19612465,958985878375883936,40100453671693041,3082442736907395527590,261542925757234959,10936542668646245,-681608,-573007705485216686756895835,-22100989,-18579648413522161794800824702,276485,29,8⟩
private def box80849a0 := curve80849a0.asBox
private theorem pass80849a0 : window curve80849a0 box80849a0 qs29 0 9=true := by decide +kernel
private theorem no80849a0 {u v:ℤ} : ¬ Parameters curve80849a0 u v := by
  apply misses (b:=box80849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80849a0
private def shape80849o0 : Shape 80849:=primeShape curve80849a0 (by
  constructor
  · change Nat.Prime 80849;norm_num
  · decide +kernel) no80849a0
theorem viaConic80849 : PowerfulEuclid.Cube.Primitive.SquareGoal 80849:=squareGoal (by decide +kernel) (clearNorm 80849 80849 (by norm_num) (by decide) (by decide) [shape80849o0] (by decide +kernel))
private def curve80897a0 : Chart := ⟨80897,20555993,10337668,43762393807,3261545587,190257796015996,-13345741721,-994638118,-1238,71829815675439327,-953,55293872648379385,276362,30,5⟩
private def box80897a0 := curve80897a0.asBox
private theorem pass80897a0 : window curve80897a0 box80897a0 qs29 0 6=true := by decide +kernel
private theorem no80897a0 {u v:ℤ} : ¬ Parameters curve80897a0 u v := by
  apply misses (b:=box80897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80897a0
private def shape80897o0 : Shape 80897:=primeShape curve80897a0 (by
  constructor
  · change Nat.Prime 80897;norm_num
  · decide +kernel) no80897a0
theorem viaConic80897 : PowerfulEuclid.Cube.Primitive.SquareGoal 80897:=squareGoal (by decide +kernel) (clearNorm 80897 80897 (by norm_num) (by decide) (by decide) [shape80897o0] (by decide +kernel))
private def curve80929a0 : Chart := ⟨80929,17374960,15104817,27548431711,495194256,113003369490116,-12160525331,-218590385,-579,28881876963813268,-2165,107995273966590199,276280,15,12⟩
private def box80929a0 := curve80929a0.asBox
private theorem pass80929a0 : window curve80929a0 box80929a0 qs29 0 13=true := by decide +kernel
private theorem no80929a0 {u v:ℤ} : ¬ Parameters curve80929a0 u v := by
  apply misses (b:=box80929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass80929a0
private def shape80929o0 : Shape 80929:=primeShape curve80929a0 (by
  constructor
  · change Nat.Prime 80929;norm_num
  · decide +kernel) no80929a0
theorem viaConic80929 : PowerfulEuclid.Cube.Primitive.SquareGoal 80929:=squareGoal (by decide +kernel) (clearNorm 80929 80929 (by norm_num) (by decide) (by decide) [shape80929o0] (by decide +kernel))
private def curve81041a0 : Chart := ⟨81041,20785336,10010905,412601288407,80956859308,1653323306386180,102579745508,20127261495,21,8631934180314850,-21890,-8997763771766288881,275994,36,5⟩
private def box81041a0 := curve81041a0.asBox
private theorem pass81041a0 : window curve81041a0 box81041a0 qs29 0 6=true := by decide +kernel
private theorem no81041a0 {u v:ℤ} : ¬ Parameters curve81041a0 u v := by
  apply misses (b:=box81041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81041a0
private def shape81041o0 : Shape 81041:=primeShape curve81041a0 (by
  constructor
  · change Nat.Prime 81041;norm_num
  · decide +kernel) no81041a0
theorem viaConic81041 : PowerfulEuclid.Cube.Primitive.SquareGoal 81041:=squareGoal (by decide +kernel) (clearNorm 81041 81041 (by norm_num) (by decide) (by decide) [shape81041o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,7,5,3,0,23,3,5,7,3,0,0,3,29,0,3,0,5,3,13,11,3,5,0,3,19,131,3,23,7,3]
private def accepted : List ℕ:=[80657,80737,80833,80849,80897,80929,81041]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5041+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5041 {b : ℕ} (lo : 80657≤b) (hi : b<81169) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5041,by omega⟩
  have eq : 16*(5041+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic80657
  · exact viaConic80737
  · exact viaConic80833
  · exact viaConic80849
  · exact viaConic80897
  · exact viaConic80929
  · exact viaConic81041
#print axioms conicRange5041
end PrimeQuartic191889.AllSmall
