import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve17377a0 : Chart := ⟨17377,2096847,922168,26074568,2096847,36270560457,-1616679,-130009,3,-6746557037,478,-1074951421229,875885,157,10⟩
private def box17377a0 := curve17377a0.asBox
private theorem pass17377a0 : window curve17377a0 box17377a0 qs29 0 11=true := by decide +kernel
private theorem no17377a0 {u v:ℤ} : ¬ Parameters curve17377a0 u v := by
  apply misses (b:=box17377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17377a0
private def shape17377o0 : Shape 17377:=primeShape curve17377a0 (by
  constructor
  · change Nat.Prime 17377;norm_num
  · decide +kernel) no17377a0
theorem viaConic17377 : PowerfulEuclid.Cube.Primitive.SquareGoal 17377:=squareGoal (by decide +kernel) (clearNorm 17377 17377 (by norm_num) (by decide) (by decide) [shape17377o0] (by decide +kernel))
private def curve17393a0 : Chart := ⟨17393,2290444,124639,1822756210397075,40989356802038,2754521833579761992,-173315753503052,-3897450037053,539269,-141241111838498860201265,-869078,227622101389805296477259,875281,39,32⟩
private def box17393a0 := curve17393a0.asBox
private theorem pass17393a0 : window curve17393a0 box17393a0 qs29 0 33=true := by decide +kernel
private theorem no17393a0 {u v:ℤ} : ¬ Parameters curve17393a0 u v := by
  apply misses (b:=box17393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17393a0
private def shape17393o0 : Shape 17393:=primeShape curve17393a0 (by
  constructor
  · change Nat.Prime 17393;norm_num
  · decide +kernel) no17393a0
theorem viaConic17393 : PowerfulEuclid.Cube.Primitive.SquareGoal 17393:=squareGoal (by decide +kernel) (clearNorm 17393 17393 (by norm_num) (by decide) (by decide) [shape17393o0] (by decide +kernel))
private def curve17489a0 : Chart := ⟨17489,1554865,1712212,2618425409,601965,3264198531100,968064669,222554,-487,-587718944168911,-1177,-1420421349664904,871675,47,41⟩
private def box17489a0 := curve17489a0.asBox
private theorem pass17489a0 : window curve17489a0 box17489a0 qs29 0 42=true := by decide +kernel
private theorem no17489a0 {u v:ℤ} : ¬ Parameters curve17489a0 u v := by
  apply misses (b:=box17489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17489a0
private def shape17489o0 : Shape 17489:=primeShape curve17489a0 (by
  constructor
  · change Nat.Prime 17489;norm_num
  · decide +kernel) no17489a0
theorem viaConic17489 : PowerfulEuclid.Cube.Primitive.SquareGoal 17489:=squareGoal (by decide +kernel) (clearNorm 17489 17489 (by norm_num) (by decide) (by decide) [shape17489o0] (by decide +kernel))
private def curve17569a0 : Chart := ⟨17569,1270700,1951497,554103,50828,526247698,-133184,-12217,2,-252977419,21,-2656262900,868696,72,34⟩
private def box17569a0 := curve17569a0.asBox
private theorem pass17569a0 : window curve17569a0 box17569a0 qs29 0 35=true := by decide +kernel
private theorem no17569a0 {u v:ℤ} : ¬ Parameters curve17569a0 u v := by
  apply misses (b:=box17569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤34 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17569a0
private def shape17569o0 : Shape 17569:=primeShape curve17569a0 (by
  constructor
  · change Nat.Prime 17569;norm_num
  · decide +kernel) no17569a0
theorem viaConic17569 : PowerfulEuclid.Cube.Primitive.SquareGoal 17569:=squareGoal (by decide +kernel) (clearNorm 17569 17569 (by norm_num) (by decide) (by decide) [shape17569o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,103,3,19,47,3,11,7,3,13,5,3,0,0,3,5,107,3,101,0,3,7,13,3,0,5,3,79,7,3,5]
private def accepted : List ℕ:=[17377,17393,17489,17569]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1073+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1073 {b : ℕ} (lo : 17169≤b) (hi : b<17681) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1073,by omega⟩
  have eq : 16*(1073+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic17377
  · exact viaConic17393
  · exact viaConic17489
  · exact viaConic17569
#print axioms conicRange1073
end PrimeQuartic191889.AllSmall
