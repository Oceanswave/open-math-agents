import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve83761a0 : Chart := ⟨83761,24081705,2780416,1847228183,704969,9064523792776,154665653,59026,139,105495303784340,-686,-520645887741419,269244,14,8⟩
private def box83761a0 := curve83761a0.asBox
private theorem pass83761a0 : window curve83761a0 box83761a0 qs29 0 9=true := by decide +kernel
private theorem no83761a0 {u v:ℤ} : ¬ Parameters curve83761a0 u v := by
  apply misses (b:=box83761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83761a0
private def shape83761o0 : Shape 83761:=primeShape curve83761a0 (by
  constructor
  · change Nat.Prime 83761;norm_num
  · decide +kernel) no83761a0
theorem viaConic83761 : PowerfulEuclid.Cube.Primitive.SquareGoal 83761:=squareGoal (by decide +kernel) (clearNorm 83761 83761 (by norm_num) (by decide) (by decide) [shape83761o0] (by decide +kernel))
private def curve83777a0 : Chart := ⟨83777,23915617,4004912,2030280673249,2287954944,9926922396769169,446398425216,503053345,-1224,-2671545763234304641,-77833,-169881063226973556473,269206,44,2⟩
private def box83777a0 := curve83777a0.asBox
private theorem pass83777a0 : window curve83777a0 box83777a0 qs29 0 3=true := by decide +kernel
private theorem no83777a0 {u v:ℤ} : ¬ Parameters curve83777a0 u v := by
  apply misses (b:=box83777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83777a0
private def shape83777o0 : Shape 83777:=primeShape curve83777a0 (by
  constructor
  · change Nat.Prime 83777;norm_num
  · decide +kernel) no83777a0
theorem viaConic83777 : PowerfulEuclid.Cube.Primitive.SquareGoal 83777:=squareGoal (by decide +kernel) (clearNorm 83777 83777 (by norm_num) (by decide) (by decide) [shape83777o0] (by decide +kernel))
private def curve83857a0 : Chart := ⟨83857,23196313,7184232,57141221,3605904,269214697543,-27519333,-1736611,47,-6093755308072,-114,14780597981281,269013,13,12⟩
private def box83857a0 := curve83857a0.asBox
private theorem pass83857a0 : window curve83857a0 box83857a0 qs29 0 13=true := by decide +kernel
private theorem no83857a0 {u v:ℤ} : ¬ Parameters curve83857a0 u v := by
  apply misses (b:=box83857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83857a0
private def shape83857o0 : Shape 83857:=primeShape curve83857a0 (by
  constructor
  · change Nat.Prime 83857;norm_num
  · decide +kernel) no83857a0
theorem viaConic83857 : PowerfulEuclid.Cube.Primitive.SquareGoal 83857:=squareGoal (by decide +kernel) (clearNorm 83857 83857 (by norm_num) (by decide) (by decide) [shape83857o0] (by decide +kernel))
private def curve83873a0 : Chart := ⟨83873,8029879,22924676,2204565555930760424,10061360495828125,6165086815623370734473,-937897120778355517,-4280444741034801,-6169301,16181073906417866966800761269,-18136091,47568019269041974015499095480,268974,24,9⟩
private def box83873a0 := curve83873a0.asBox
private theorem pass83873a0 : window curve83873a0 box83873a0 qs29 0 10=true := by decide +kernel
private theorem no83873a0 {u v:ℤ} : ¬ Parameters curve83873a0 u v := by
  apply misses (b:=box83873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83873a0
private def shape83873o0 : Shape 83873:=primeShape curve83873a0 (by
  constructor
  · change Nat.Prime 83873;norm_num
  · decide +kernel) no83873a0
theorem viaConic83873 : PowerfulEuclid.Cube.Primitive.SquareGoal 83873:=squareGoal (by decide +kernel) (clearNorm 83873 83873 (by norm_num) (by decide) (by decide) [shape83873o0] (by decide +kernel))
private def curve83921a0 : Chart := ⟨83921,23790769,5003260,572208681668261,47581538000,2790943768199386493,125972580076269,10475145341,-82921,-50949180034488545881747,-370588,-227700518935143585355035,268859,44,2⟩
private def box83921a0 := curve83921a0.asBox
private theorem pass83921a0 : window curve83921a0 box83921a0 qs29 0 3=true := by decide +kernel
private theorem no83921a0 {u v:ℤ} : ¬ Parameters curve83921a0 u v := by
  apply misses (b:=box83921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83921a0
private def shape83921o0 : Shape 83921:=primeShape curve83921a0 (by
  constructor
  · change Nat.Prime 83921;norm_num
  · decide +kernel) no83921a0
theorem viaConic83921 : PowerfulEuclid.Cube.Primitive.SquareGoal 83921:=squareGoal (by decide +kernel) (clearNorm 83921 83921 (by norm_num) (by decide) (by decide) [shape83921o0] (by decide +kernel))
private def curve83969a0 : Chart := ⟨83969,22262303,9820280,3587533061392688614161804,79507560575938459924939,16756541235679148229793191235,56130920776596894090545,1243983681113728415389,-12301966390,-3225263265758990263647278053567281563,-26659168107,-6989357056047097392951748796236299116,268744,13,11⟩
private def box83969a0 := curve83969a0.asBox
private theorem pass83969a0 : window curve83969a0 box83969a0 qs29 0 12=true := by decide +kernel
private theorem no83969a0 {u v:ℤ} : ¬ Parameters curve83969a0 u v := by
  apply misses (b:=box83969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass83969a0
private def shape83969o0 : Shape 83969:=primeShape curve83969a0 (by
  constructor
  · change Nat.Prime 83969;norm_num
  · decide +kernel) no83969a0
theorem viaConic83969 : PowerfulEuclid.Cube.Primitive.SquareGoal 83969:=squareGoal (by decide +kernel) (clearNorm 83969 83969 (by norm_num) (by decide) (by decide) [shape83969o0] (by decide +kernel))
private def curve84017a0 : Chart := ⟨84017,23692588,5632513,20521006046021,116162162516,99749951804341138,-3103111241702,-17565616011,-33290,502140425204900253677,65403,-986527192240194992227,268629,16,8⟩
private def box84017a0 := curve84017a0.asBox
private theorem pass84017a0 : window curve84017a0 box84017a0 qs29 0 9=true := by decide +kernel
private theorem no84017a0 {u v:ℤ} : ¬ Parameters curve84017a0 u v := by
  apply misses (b:=box84017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84017a0
private def shape84017o0 : Shape 84017:=primeShape curve84017a0 (by
  constructor
  · change Nat.Prime 84017;norm_num
  · decide +kernel) no84017a0
theorem viaConic84017 : PowerfulEuclid.Cube.Primitive.SquareGoal 84017:=squareGoal (by decide +kernel) (clearNorm 84017 84017 (by norm_num) (by decide) (by decide) [shape84017o0] (by decide +kernel))
private def ws : Array ℕ:=#[101,3,0,0,3,11,5,3,0,0,3,5,0,3,37,0,3,167,0,3,7,5,3,13,19,3,5,7,3,59,107,3]
private def accepted : List ℕ:=[83761,83777,83857,83873,83921,83969,84017]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5233+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5233 {b : ℕ} (lo : 83729≤b) (hi : b<84241) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5233,by omega⟩
  have eq : 16*(5233+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic83761
  · exact viaConic83777
  · exact viaConic83857
  · exact viaConic83873
  · exact viaConic83921
  · exact viaConic83969
  · exact viaConic84017
#print axioms conicRange5233
end PrimeQuartic191889.AllSmall
