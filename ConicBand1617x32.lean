import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve25873a0 : Chart := ⟨25873,3889809,1479556,10003753662050311,6722105905156752,3809987449822435167,-4119796317396021,-2768331577202681,451274,-708070683950704496345733,1014327,-1591528013224041800912258,649820,80,80⟩
private def box25873a0 := curve25873a0.asBox
private theorem pass25873a0 : window curve25873a0 box25873a0 qs29 0 81=true := by decide +kernel
private theorem no25873a0 {u v:ℤ} : ¬ Parameters curve25873a0 u v := by
  apply misses (b:=box25873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤80 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25873a0
private def shape25873o0 : Shape 25873:=primeShape curve25873a0 (by
  constructor
  · change Nat.Prime 25873;norm_num
  · decide +kernel) no25873a0
theorem viaConic25873 : PowerfulEuclid.Cube.Primitive.SquareGoal 25873:=squareGoal (by decide +kernel) (clearNorm 25873 25873 (by norm_num) (by decide) (by decide) [shape25873o0] (by decide +kernel))
private def curve25889a0 : Chart := ⟨25889,3957280,1300687,5748125638618297,47512101161890,11403196978736635810,1798651299193974,14867055429013,412351,1471344608381994999174051,-1817678,-6485811178036594809055127,649519,31,27⟩
private def box25889a0 := curve25889a0.asBox
private theorem pass25889a0 : window curve25889a0 box25889a0 qs29 0 28=true := by decide +kernel
private theorem no25889a0 {u v:ℤ} : ¬ Parameters curve25889a0 u v := by
  apply misses (b:=box25889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25889a0
private def shape25889o0 : Shape 25889:=primeShape curve25889a0 (by
  constructor
  · change Nat.Prime 25889;norm_num
  · decide +kernel) no25889a0
theorem viaConic25889 : PowerfulEuclid.Cube.Primitive.SquareGoal 25889:=squareGoal (by decide +kernel) (clearNorm 25889 25889 (by norm_num) (by decide) (by decide) [shape25889o0] (by decide +kernel))
private def curve25969a0 : Chart := ⟨25969,4129928,675945,87145893,32169548,152644769660,-4639388,-1712611,-130,1056425925213,107,-869519799983,648017,46,23⟩
private def box25969a0 := curve25969a0.asBox
private theorem pass25969a0 : window curve25969a0 box25969a0 qs29 0 24=true := by decide +kernel
private theorem no25969a0 {u v:ℤ} : ¬ Parameters curve25969a0 u v := by
  apply misses (b:=box25969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25969a0
private def shape25969o0 : Shape 25969:=primeShape curve25969a0 (by
  constructor
  · change Nat.Prime 25969;norm_num
  · decide +kernel) no25969a0
theorem viaConic25969 : PowerfulEuclid.Cube.Primitive.SquareGoal 25969:=squareGoal (by decide +kernel) (clearNorm 25969 25969 (by norm_num) (by decide) (by decide) [shape25969o0] (by decide +kernel))
private def curve26017a0 : Chart := ⟨26017,2924407,3009708,4390595871309431,1925829,7508313052793920016,65103316909815,28556,-432611,-48163670984888157293428,1565900,174335586462749133761691,647120,38,29⟩
private def box26017a0 := curve26017a0.asBox
private theorem pass26017a0 : window curve26017a0 box26017a0 qs29 0 30=true := by decide +kernel
private theorem no26017a0 {u v:ℤ} : ¬ Parameters curve26017a0 u v := by
  apply misses (b:=box26017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26017a0
private def shape26017o0 : Shape 26017:=primeShape curve26017a0 (by
  constructor
  · change Nat.Prime 26017;norm_num
  · decide +kernel) no26017a0
theorem viaConic26017 : PowerfulEuclid.Cube.Primitive.SquareGoal 26017:=squareGoal (by decide +kernel) (clearNorm 26017 26017 (by norm_num) (by decide) (by decide) [shape26017o0] (by decide +kernel))
private def curve26113a0 : Chart := ⟨26113,3511196,2340441,66020843318101,3243531856988,119436697863101466,2807053562973,137907472825,-72595,-368649907700808623182,124347,631455473143776429049,645335,36,29⟩
private def box26113a0 := curve26113a0.asBox
private theorem pass26113a0 : window curve26113a0 box26113a0 qs29 0 30=true := by decide +kernel
private theorem no26113a0 {u v:ℤ} : ¬ Parameters curve26113a0 u v := by
  apply misses (b:=box26113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26113a0
private def shape26113o0 : Shape 26113:=primeShape curve26113a0 (by
  constructor
  · change Nat.Prime 26113;norm_num
  · decide +kernel) no26113a0
theorem viaConic26113 : PowerfulEuclid.Cube.Primitive.SquareGoal 26113:=squareGoal (by decide +kernel) (clearNorm 26113 26113 (by norm_num) (by decide) (by decide) [shape26113o0] (by decide +kernel))
private def curve26161a0 : Chart := ⟨26161,4231359,11620,65844380,4231359,135139733289,-27586579,-1772797,3,-169856998961,682,-38614157763801,644447,98,6⟩
private def box26161a0 := curve26161a0.asBox
private theorem pass26161a0 : window curve26161a0 box26161a0 qs29 0 7=true := by decide +kernel
private theorem no26161a0 {u v:ℤ} : ¬ Parameters curve26161a0 u v := by
  apply misses (b:=box26161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26161a0
private def shape26161o0 : Shape 26161:=primeShape curve26161a0 (by
  constructor
  · change Nat.Prime 26161;norm_num
  · decide +kernel) no26161a0
theorem viaConic26161 : PowerfulEuclid.Cube.Primitive.SquareGoal 26161:=squareGoal (by decide +kernel) (clearNorm 26161 26161 (by norm_num) (by decide) (by decide) [shape26161o0] (by decide +kernel))
private def curve26177a0 : Chart := ⟨26177,1240112,4049633,1449,16,1554236,-634,-7,0,1,1,-680048,644152,63,23⟩
private def box26177a0 := curve26177a0.asBox
private theorem pass26177a0 : window curve26177a0 box26177a0 qs29 0 24=true := by decide +kernel
private theorem no26177a0 {u v:ℤ} : ¬ Parameters curve26177a0 u v := by
  apply misses (b:=box26177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26177a0
private def shape26177o0 : Shape 26177:=primeShape curve26177a0 (by
  constructor
  · change Nat.Prime 26177;norm_num
  · decide +kernel) no26177a0
theorem viaConic26177 : PowerfulEuclid.Cube.Primitive.SquareGoal 26177:=squareGoal (by decide +kernel) (clearNorm 26177 26177 (by norm_num) (by decide) (by decide) [shape26177o0] (by decide +kernel))
private def curve26209a0 : Chart := ⟨26209,4168152,793585,15121208817,1954901882,29836307603970,-2001611930,-258772627,-119,469986525973618,2928,-11564038218913895,643562,31,26⟩
private def box26209a0 := curve26209a0.asBox
private theorem pass26209a0 : window curve26209a0 box26209a0 qs29 0 27=true := by decide +kernel
private theorem no26209a0 {u v:ℤ} : ¬ Parameters curve26209a0 u v := by
  apply misses (b:=box26209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26209a0
private def shape26209o0 : Shape 26209:=primeShape curve26209a0 (by
  constructor
  · change Nat.Prime 26209;norm_num
  · decide +kernel) no26209a0
theorem viaConic26209 : PowerfulEuclid.Cube.Primitive.SquareGoal 26209:=squareGoal (by decide +kernel) (clearNorm 26209 26209 (by norm_num) (by decide) (by decide) [shape26209o0] (by decide +kernel))
private def curve26321a0 : Chart := ⟨26321,3980081,1547260,9642113,2714000,16116249017,4455754,1254177,-39,-290454135922,-46,-342586929549,641507,39,28⟩
private def box26321a0 := curve26321a0.asBox
private theorem pass26321a0 : window curve26321a0 box26321a0 qs29 0 29=true := by decide +kernel
private theorem no26321a0 {u v:ℤ} : ¬ Parameters curve26321a0 u v := by
  apply misses (b:=box26321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass26321a0
private def shape26321o0 : Shape 26321:=primeShape curve26321a0 (by
  constructor
  · change Nat.Prime 26321;norm_num
  · decide +kernel) no26321a0
theorem viaConic26321 : PowerfulEuclid.Cube.Primitive.SquareGoal 26321:=squareGoal (by decide +kernel) (clearNorm 26321 26321 (by norm_num) (by decide) (by decide) [shape26321o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,7,37,3,0,5,3,0,7,3,5,11,3,0,29,3,0,0,3,0,5,3,7,13,3,5,0,3,19,7]
private def accepted : List ℕ:=[25873,25889,25969,26017,26113,26161,26177,26209,26321]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1617+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1617 {b : ℕ} (lo : 25873≤b) (hi : b<26385) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1617,by omega⟩
  have eq : 16*(1617+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic25873
  · exact viaConic25889
  · exact viaConic25969
  · exact viaConic26017
  · exact viaConic26113
  · exact viaConic26161
  · exact viaConic26177
  · exact viaConic26209
  · exact viaConic26321
#print axioms conicRange1617
end PrimeQuartic191889.AllSmall
