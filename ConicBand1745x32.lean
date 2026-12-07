import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve27953a0 : Chart := ⟨27953,4625399,668824,38719650277017,24789247765625,52992408378527956,-6442356431624,-4124550935647,28673,-252813415124839261439,-120292,1060629558546268769819,613206,44,33⟩
private def box27953a0 := curve27953a0.asBox
private theorem pass27953a0 : window curve27953a0 box27953a0 qs29 0 34=true := by decide +kernel
private theorem no27953a0 {u v:ℤ} : ¬ Parameters curve27953a0 u v := by
  apply misses (b:=box27953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27953a0
private def shape27953o0 : Shape 27953:=primeShape curve27953a0 (by
  constructor
  · change Nat.Prime 27953;norm_num
  · decide +kernel) no27953a0
theorem viaConic27953 : PowerfulEuclid.Cube.Primitive.SquareGoal 27953:=squareGoal (by decide +kernel) (clearNorm 27953 27953 (by norm_num) (by decide) (by decide) [shape27953o0] (by decide +kernel))
private def curve28001a0 : Chart := ⟨28001,3645551,2943520,1440,49,2671193,-529,-18,0,1,1,-981294,612418,41,23⟩
private def box28001a0 := curve28001a0.asBox
private theorem pass28001a0 : window curve28001a0 box28001a0 qs29 0 24=true := by decide +kernel
private theorem no28001a0 {u v:ℤ} : ¬ Parameters curve28001a0 u v := by
  apply misses (b:=box28001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28001a0
private def shape28001o0 : Shape 28001:=primeShape curve28001a0 (by
  constructor
  · change Nat.Prime 28001;norm_num
  · decide +kernel) no28001a0
theorem viaConic28001 : PowerfulEuclid.Cube.Primitive.SquareGoal 28001:=squareGoal (by decide +kernel) (clearNorm 28001 28001 (by norm_num) (by decide) (by decide) [shape28001o0] (by decide +kernel))
private def curve28081a0 : Chart := ⟨28081,4705596,20735,8058208275,7245545836,7490074688022,913059209,820978079,888,753632410047965,1051,891968088919382,611109,66,38⟩
private def box28081a0 := curve28081a0.asBox
private theorem pass28081a0 : window curve28081a0 box28081a0 qs29 0 39=true := by decide +kernel
private theorem no28081a0 {u v:ℤ} : ¬ Parameters curve28081a0 u v := by
  apply misses (b:=box28081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28081a0
private def shape28081o0 : Shape 28081:=primeShape curve28081a0 (by
  constructor
  · change Nat.Prime 28081;norm_num
  · decide +kernel) no28081a0
theorem viaConic28081 : PowerfulEuclid.Cube.Primitive.SquareGoal 28081:=squareGoal (by decide +kernel) (clearNorm 28081 28081 (by norm_num) (by decide) (by decide) [shape28081o0] (by decide +kernel))
private def curve28097a0 : Chart := ⟨28097,3112967,3534172,33927332,3112967,52976755403,-5267315,-483297,-11,90472715103,-153,1258393219160,610848,49,22⟩
private def box28097a0 := curve28097a0.asBox
private theorem pass28097a0 : window curve28097a0 box28097a0 qs29 0 23=true := by decide +kernel
private theorem no28097a0 {u v:ℤ} : ¬ Parameters curve28097a0 u v := by
  apply misses (b:=box28097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28097a0
private def shape28097o0 : Shape 28097:=primeShape curve28097a0 (by
  constructor
  · change Nat.Prime 28097;norm_num
  · decide +kernel) no28097a0
theorem viaConic28097 : PowerfulEuclid.Cube.Primitive.SquareGoal 28097:=squareGoal (by decide +kernel) (clearNorm 28097 28097 (by norm_num) (by decide) (by decide) [shape28097o0] (by decide +kernel))
private def curve28289a0 : Chart := ⟨28289,4457063,1665340,7901448558248180276,4823416099752165671,6901697753823494220325,-2504606443462377811,-1528929658135729805,-27651007,60492239784156182064280640526,-16946518,37073978186852972630024253067,607736,50,48⟩
private def box28289a0 := curve28289a0.asBox
private theorem pass28289a0 : window curve28289a0 box28289a0 qs29 0 49=true := by decide +kernel
private theorem no28289a0 {u v:ℤ} : ¬ Parameters curve28289a0 u v := by
  apply misses (b:=box28289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤48 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28289a0
private def shape28289o0 : Shape 28289:=primeShape curve28289a0 (by
  constructor
  · change Nat.Prime 28289;norm_num
  · decide +kernel) no28289a0
theorem viaConic28289 : PowerfulEuclid.Cube.Primitive.SquareGoal 28289:=squareGoal (by decide +kernel) (clearNorm 28289 28289 (by norm_num) (by decide) (by decide) [shape28289o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,7,0,3,5,0,3,17,7,3,0,0,3,23,5,3,19,11,3,5,31,3,7,0,3,127,43,3,11,5,3,157]
private def accepted : List ℕ:=[27953,28001,28081,28097,28289]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1745+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1745 {b : ℕ} (lo : 27921≤b) (hi : b<28433) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1745,by omega⟩
  have eq : 16*(1745+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic27953
  · exact viaConic28001
  · exact viaConic28081
  · exact viaConic28097
  · exact viaConic28289
#print axioms conicRange1745
end PrimeQuartic191889.AllSmall
