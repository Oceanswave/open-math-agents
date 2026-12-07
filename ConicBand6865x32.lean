import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve109841a0 : Chart := ⟨109841,12924920,34032089,29065388335083837,23193629030530,104273869507880796670,-5832423229669867,-4654163198457,-930515,19470260838666589602291848,-1425212,29821388575571256240105285,219712,13,11⟩
private def box109841a0 := curve109841a0.asBox
private theorem pass109841a0 : window curve109841a0 box109841a0 qs29 0 12=true := by decide +kernel
private theorem no109841a0 {u v:ℤ} : ¬ Parameters curve109841a0 u v := by
  apply misses (b:=box109841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109841a0
private def shape109841o0 : Shape 109841:=primeShape curve109841a0 (by
  constructor
  · change Nat.Prime 109841;norm_num
  · decide +kernel) no109841a0
theorem viaConic109841 : PowerfulEuclid.Cube.Primitive.SquareGoal 109841:=squareGoal (by decide +kernel) (clearNorm 109841 109841 (by norm_num) (by decide) (by decide) [shape109841o0] (by decide +kernel))
private def curve109873a0 : Chart := ⟨109873,35389684,8600319,2419417541773735663,254689727856275250,13937780526318930148736,1079123111420031320,113598238760181727,16611925,103269898921466235103640786062,8975698,55798435473890391600448376463,219664,11,8⟩
private def box109873a0 := curve109873a0.asBox
private theorem pass109873a0 : window curve109873a0 box109873a0 qs29 0 9=true := by decide +kernel
private theorem no109873a0 {u v:ℤ} : ¬ Parameters curve109873a0 u v := by
  apply misses (b:=box109873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109873a0
private def shape109873o0 : Shape 109873:=primeShape curve109873a0 (by
  constructor
  · change Nat.Prime 109873;norm_num
  · decide +kernel) no109873a0
theorem viaConic109873 : PowerfulEuclid.Cube.Primitive.SquareGoal 109873:=squareGoal (by decide +kernel) (clearNorm 109873 109873 (by norm_num) (by decide) (by decide) [shape109873o0] (by decide +kernel))
private def curve109937a0 : Chart := ⟨109937,36239632,3924727,3405743868826087,159944189213952,20375080073586610372,-819314855032511,-38477541249833,199853,-979600147222481569444219,-929859,4557800049517142548182074,219568,12,6⟩
private def box109937a0 := curve109937a0.asBox
private theorem pass109937a0 : window curve109937a0 box109937a0 qs29 0 7=true := by decide +kernel
private theorem no109937a0 {u v:ℤ} : ¬ Parameters curve109937a0 u v := by
  apply misses (b:=box109937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109937a0
private def shape109937o0 : Shape 109937:=primeShape curve109937a0 (by
  constructor
  · change Nat.Prime 109937;norm_num
  · decide +kernel) no109937a0
theorem viaConic109937 : PowerfulEuclid.Cube.Primitive.SquareGoal 109937:=squareGoal (by decide +kernel) (clearNorm 109937 109937 (by norm_num) (by decide) (by decide) [shape109937o0] (by decide +kernel))
private def curve110017a0 : Chart := ⟨110017,22001977,29112372,6342472217377043,282906672841728,27907656420343674673,-1052845077738213,-46962270823141,143802,-666183990117829467445039,2483063,-11503155846608169503362129,219448,41,3⟩
private def box110017a0 := curve110017a0.asBox
private theorem pass110017a0 : window curve110017a0 box110017a0 qs29 0 4=true := by decide +kernel
private theorem no110017a0 {u v:ℤ} : ¬ Parameters curve110017a0 u v := by
  apply misses (b:=box110017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110017a0
private def shape110017o0 : Shape 110017:=primeShape curve110017a0 (by
  constructor
  · change Nat.Prime 110017;norm_num
  · decide +kernel) no110017a0
theorem viaConic110017 : PowerfulEuclid.Cube.Primitive.SquareGoal 110017:=squareGoal (by decide +kernel) (clearNorm 110017 110017 (by norm_num) (by decide) (by decide) [shape110017o0] (by decide +kernel))
private def curve110129a0 : Chart := ⟨110129,36171592,5225335,51485252745263694581323,23079594031166816718508,253368569698015527323951060,-18644323038801639996662,-8357799248854952674165,-521011030,47803910801145380384122154245926233,1882076507,-172684669385136182457663021691667571,219281,58,2⟩
private def box110129a0 := curve110129a0.asBox
private theorem pass110129a0 : window curve110129a0 box110129a0 qs29 0 3=true := by decide +kernel
private theorem no110129a0 {u v:ℤ} : ¬ Parameters curve110129a0 u v := by
  apply misses (b:=box110129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110129a0
private def shape110129o0 : Shape 110129:=primeShape curve110129a0 (by
  constructor
  · change Nat.Prime 110129;norm_num
  · decide +kernel) no110129a0
theorem viaConic110129 : PowerfulEuclid.Cube.Primitive.SquareGoal 110129:=squareGoal (by decide +kernel) (clearNorm 110129 110129 (by norm_num) (by decide) (by decide) [shape110129o0] (by decide +kernel))
private def curve110161a0 : Chart := ⟨110161,28796175,22530716,13044484,1151847,64688879367,-5336299,-471203,1,-26463231683,-210,5557278653431,219233,56,2⟩
private def box110161a0 := curve110161a0.asBox
private theorem pass110161a0 : window curve110161a0 box110161a0 qs29 0 3=true := by decide +kernel
private theorem no110161a0 {u v:ℤ} : ¬ Parameters curve110161a0 u v := by
  apply misses (b:=box110161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110161a0
private def shape110161o0 : Shape 110161:=primeShape curve110161a0 (by
  constructor
  · change Nat.Prime 110161;norm_num
  · decide +kernel) no110161a0
theorem viaConic110161 : PowerfulEuclid.Cube.Primitive.SquareGoal 110161:=squareGoal (by decide +kernel) (clearNorm 110161 110161 (by norm_num) (by decide) (by decide) [shape110161o0] (by decide +kernel))
private def shape110177o0 : Shape 110177:=badShape 110177 17 14202628 33700457 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape110177o1 : Shape 110177:=badShape 110177 17 17525783 32098012 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic110177 : PowerfulEuclid.Cube.Primitive.SquareGoal 110177:=squareGoal (by decide +kernel) (clearNorm 110177 17 (by norm_num) (by decide) (by decide) [shape110177o0,shape110177o1] (by decide +kernel))
private def curve110273a0 : Chart := ⟨110273,36545564,2314361,288474608553863040270,218910414224512692979,998800173785994528321296,-43777598842352872399,-33220852068665303506,-8723396,1322234673316234135269742244187,421455087,-63881374785337044883951042230733,219066,38,5⟩
private def box110273a0 := curve110273a0.asBox
private theorem pass110273a0 : window curve110273a0 box110273a0 qs29 0 6=true := by decide +kernel
private theorem no110273a0 {u v:ℤ} : ¬ Parameters curve110273a0 u v := by
  apply misses (b:=box110273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110273a0
private def shape110273o0 : Shape 110273:=primeShape curve110273a0 (by
  constructor
  · change Nat.Prime 110273;norm_num
  · decide +kernel) no110273a0
theorem viaConic110273 : PowerfulEuclid.Cube.Primitive.SquareGoal 110273:=squareGoal (by decide +kernel) (clearNorm 110273 110273 (by norm_num) (by decide) (by decide) [shape110273o0] (by decide +kernel))
private def curve110321a0 : Chart := ⟨110321,26635831,25163840,2168176990780012701205,105073435700125062389,10651535175056346294732632,1055826103906976738076,51167075709752050393,140850945,730583122018403009621634593015189,-785243056,-4072995913486783262369235446269553,218995,18,6⟩
private def box110321a0 := curve110321a0.asBox
private theorem pass110321a0 : window curve110321a0 box110321a0 qs29 0 7=true := by decide +kernel
private theorem no110321a0 {u v:ℤ} : ¬ Parameters curve110321a0 u v := by
  apply misses (b:=box110321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass110321a0
private def shape110321o0 : Shape 110321:=primeShape curve110321a0 (by
  constructor
  · change Nat.Prime 110321;norm_num
  · decide +kernel) no110321a0
theorem viaConic110321 : PowerfulEuclid.Cube.Primitive.SquareGoal 110321:=squareGoal (by decide +kernel) (clearNorm 110321 110321 (by norm_num) (by decide) (by decide) [shape110321o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,0,13,3,7,0,3,277,5,3,0,7,3,5,31,3,29,0,3,0,0,3,11,5,3,7,0,3,5,0,3]
private def accepted : List ℕ:=[109841,109873,109937,110017,110129,110161,110177,110273,110321]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6865+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6865 {b : ℕ} (lo : 109841≤b) (hi : b<110353) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6865,by omega⟩
  have eq : 16*(6865+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic109841
  · exact viaConic109873
  · exact viaConic109937
  · exact viaConic110017
  · exact viaConic110129
  · exact viaConic110161
  · exact viaConic110177
  · exact viaConic110273
  · exact viaConic110321
#print axioms conicRange6865
end PrimeQuartic191889.AllSmall
