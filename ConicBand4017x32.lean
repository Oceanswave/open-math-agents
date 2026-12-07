import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve64433a0 : Chart := ⟨64433,15538889,5103304,346459853307949277139,13043960962484611117,1347750729007201691030788,158120543243807427611,5953123208205667392,267727560,164678929791551532470817298712609,-42714631,-26273722882773184153979064325413,327791,16,14⟩
private def box64433a0 := curve64433a0.asBox
private theorem pass64433a0 : window curve64433a0 box64433a0 qs29 0 15=true := by decide +kernel
private theorem no64433a0 {u v:ℤ} : ¬ Parameters curve64433a0 u v := by
  apply misses (b:=box64433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass64433a0
private def shape64433o0 : Shape 64433:=primeShape curve64433a0 (by
  constructor
  · change Nat.Prime 64433;norm_num
  · decide +kernel) no64433a0
theorem viaConic64433 : PowerfulEuclid.Cube.Primitive.SquareGoal 64433:=squareGoal (by decide +kernel) (clearNorm 64433 64433 (by norm_num) (by decide) (by decide) [shape64433o0] (by decide +kernel))
private def shape64481o0 : Shape 64481:=badShape 64481 17 9370321 13427440 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape64481o1 : Shape 64481:=badShape 64481 17 10675496 12415025 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic64481 : PowerfulEuclid.Cube.Primitive.SquareGoal 64481:=squareGoal (by decide +kernel) (clearNorm 64481 17 (by norm_num) (by decide) (by decide) [shape64481o0,shape64481o1] (by decide +kernel))
private def curve64513a0 : Chart := ⟨64513,16347276,1124711,8010242113417336,388499840985375,32240328610218665214,-3767892818929207,-182744259196859,950491,-14414526007002899333393168,88600,-1343649760198104854163411,327486,19,9⟩
private def box64513a0 := curve64513a0.asBox
private theorem pass64513a0 : window curve64513a0 box64513a0 qs29 0 10=true := by decide +kernel
private theorem no64513a0 {u v:ℤ} : ¬ Parameters curve64513a0 u v := by
  apply misses (b:=box64513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass64513a0
private def shape64513o0 : Shape 64513:=primeShape curve64513a0 (by
  constructor
  · change Nat.Prime 64513;norm_num
  · decide +kernel) no64513a0
theorem viaConic64513 : PowerfulEuclid.Cube.Primitive.SquareGoal 64513:=squareGoal (by decide +kernel) (clearNorm 64513 64513 (by norm_num) (by decide) (by decide) [shape64513o0] (by decide +kernel))
private def curve64577a0 : Chart := ⟨64577,12323257,10836772,76113438859853217963373,124061182647700757008,266808789906260689435901903,4797844642502269665933,7820252105607129205,3205304337,53908126808596643635946949048493937,-827913647,-13924192268998798095906416541082974,327242,20,13⟩
private def box64577a0 := curve64577a0.asBox
private theorem pass64577a0 : window curve64577a0 box64577a0 qs29 0 14=true := by decide +kernel
private theorem no64577a0 {u v:ℤ} : ¬ Parameters curve64577a0 u v := by
  apply misses (b:=box64577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass64577a0
private def shape64577o0 : Shape 64577:=primeShape curve64577a0 (by
  constructor
  · change Nat.Prime 64577;norm_num
  · decide +kernel) no64577a0
theorem viaConic64577 : PowerfulEuclid.Cube.Primitive.SquareGoal 64577:=squareGoal (by decide +kernel) (clearNorm 64577 64577 (by norm_num) (by decide) (by decide) [shape64577o0] (by decide +kernel))
private def curve64609a0 : Chart := ⟨64609,10765620,12401623,50387144475283992359,28864178176581234,165216119641574640499032,5711639433803767718,3271901593442507,-31757543,-594758077768537299769194598519,-119860943,-2244766355451497506624153730312,327121,20,13⟩
private def box64609a0 := curve64609a0.asBox
private theorem pass64609a0 : window curve64609a0 box64609a0 qs29 0 14=true := by decide +kernel
private theorem no64609a0 {u v:ℤ} : ¬ Parameters curve64609a0 u v := by
  apply misses (b:=box64609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass64609a0
private def shape64609o0 : Shape 64609:=primeShape curve64609a0 (by
  constructor
  · change Nat.Prime 64609;norm_num
  · decide +kernel) no64609a0
theorem viaConic64609 : PowerfulEuclid.Cube.Primitive.SquareGoal 64609:=squareGoal (by decide +kernel) (clearNorm 64609 64609 (by norm_num) (by decide) (by decide) [shape64609o0] (by decide +kernel))
private def ws : Array ℕ:=#[11,53,3,131,7,3,59,5,3,37,0,3,5,0,3,0,173,3,7,0,3,0,5,3,19,7,3,5,61,3,13,239]
private def accepted : List ℕ:=[64433,64481,64513,64577,64609]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4017+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4017 {b : ℕ} (lo : 64273≤b) (hi : b<64785) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4017,by omega⟩
  have eq : 16*(4017+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic64433
  · exact viaConic64481
  · exact viaConic64513
  · exact viaConic64577
  · exact viaConic64609
#print axioms conicRange4017
end PrimeQuartic191889.AllSmall
