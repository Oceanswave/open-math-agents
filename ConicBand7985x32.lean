import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve127873a0 : Chart := ⟨127873,23167809,39422944,1774743448562179,296155257307875,5431262410686531888,295448996297800,49302209618419,316405,286082347808462114570956,53091,48003027535908288821879,196039,14,11⟩
private def box127873a0 := curve127873a0.asBox
private theorem pass127873a0 : window curve127873a0 box127873a0 qs29 0 12=true := by decide +kernel
private theorem no127873a0 {u v:ℤ} : ¬ Parameters curve127873a0 u v := by
  apply misses (b:=box127873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127873a0
private def shape127873o0 : Shape 127873:=primeShape curve127873a0 (by
  constructor
  · change Nat.Prime 127873;norm_num
  · decide +kernel) no127873a0
theorem viaConic127873 : PowerfulEuclid.Cube.Primitive.SquareGoal 127873:=squareGoal (by decide +kernel) (clearNorm 127873 127873 (by norm_num) (by decide) (by decide) [shape127873o0] (by decide +kernel))
private def curve127921a0 : Chart := ⟨127921,37127169,26736580,31380315938427292771,2077715852586140625,181420317440589096251148,13008589091778208796,861309103095069631,-42407748,-3189363479290290560599573587115,-32584181,-2450561555024911465922877448842,195984,13,7⟩
private def box127921a0 := curve127921a0.asBox
private theorem pass127921a0 : window curve127921a0 box127921a0 qs29 0 8=true := by decide +kernel
private theorem no127921a0 {u v:ℤ} : ¬ Parameters curve127921a0 u v := by
  apply misses (b:=box127921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127921a0
private def shape127921o0 : Shape 127921:=primeShape curve127921a0 (by
  constructor
  · change Nat.Prime 127921;norm_num
  · decide +kernel) no127921a0
theorem viaConic127921 : PowerfulEuclid.Cube.Primitive.SquareGoal 127921:=squareGoal (by decide +kernel) (clearNorm 127921 127921 (by norm_num) (by decide) (by decide) [shape127921o0] (by decide +kernel))
private def shape127969o0 : Shape 127969:=badShape 127969 73 1706328 45746225 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape127969o1 : Shape 127969:=badShape 127969 73 23714353 39156840 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic127969 : PowerfulEuclid.Cube.Primitive.SquareGoal 127969:=squareGoal (by decide +kernel) (clearNorm 127969 73 (by norm_num) (by decide) (by decide) [shape127969o0,shape127969o1] (by decide +kernel))
private def shape128017o0 : Shape 128017:=badShape 128017 313 9941752 44711847 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape128017o1 : Shape 128017:=badShape 128017 313 20279673 41069728 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic128017 : PowerfulEuclid.Cube.Primitive.SquareGoal 128017:=squareGoal (by decide +kernel) (clearNorm 128017 313 (by norm_num) (by decide) (by decide) [shape128017o0,shape128017o1] (by decide +kernel))
private def curve128033a0 : Chart := ⟨128033,15165736,43229329,179696492912185195,19223665871145318,430632941089091159666,47286650928018563,5058656197869913,1604331,181802637024092196508646933,-2927131,-331702207783161962998004904,195856,22,8⟩
private def box128033a0 := curve128033a0.asBox
private theorem pass128033a0 : window curve128033a0 box128033a0 qs29 0 9=true := by decide +kernel
private theorem no128033a0 {u v:ℤ} : ¬ Parameters curve128033a0 u v := by
  apply misses (b:=box128033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128033a0
private def shape128033o0 : Shape 128033:=primeShape curve128033a0 (by
  constructor
  · change Nat.Prime 128033;norm_num
  · decide +kernel) no128033a0
theorem viaConic128033 : PowerfulEuclid.Cube.Primitive.SquareGoal 128033:=squareGoal (by decide +kernel) (clearNorm 128033 128033 (by norm_num) (by decide) (by decide) [shape128033o0] (by decide +kernel))
private def curve128113a0 : Chart := ⟨128113,44079201,12638636,12351807,2000000,76969349007,-130046,-21057,1,-810371791,-42,34035615223,195764,10,8⟩
private def box128113a0 := curve128113a0.asBox
private theorem pass128113a0 : window curve128113a0 box128113a0 qs29 0 9=true := by decide +kernel
private theorem no128113a0 {u v:ℤ} : ¬ Parameters curve128113a0 u v := by
  apply misses (b:=box128113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128113a0
private def shape128113o0 : Shape 128113:=primeShape curve128113a0 (by
  constructor
  · change Nat.Prime 128113;norm_num
  · decide +kernel) no128113a0
theorem viaConic128113 : PowerfulEuclid.Cube.Primitive.SquareGoal 128113:=squareGoal (by decide +kernel) (clearNorm 128113 128113 (by norm_num) (by decide) (by decide) [shape128113o0] (by decide +kernel))
private def curve128129a0 : Chart := ⟨128129,41360033,19820360,69990160386141807671780044311150371491478517,10385604375437077270260016000085605563840284,411499231414123100168181017100869616247382373277,-6790565129609490850321027612096790955759398,-1007629108615768936996167593725787542118443,72096825449257404331,-2878419585237948379318411171358663611351379850851973648509688935575,-26489400768594007966,1057572361867751336346256927115222686058951090722580041619567514521,195745,10,10⟩
private def box128129a0 := curve128129a0.asBox
private theorem pass128129a0 : window curve128129a0 box128129a0 qs29 0 11=true := by decide +kernel
private theorem no128129a0 {u v:ℤ} : ¬ Parameters curve128129a0 u v := by
  apply misses (b:=box128129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128129a0
private def curve128129a1 : Chart := ⟨128129,41360033,19820360,18021933721883156807720501065275542628693378162079968911649933,2674214098520031440433226097895149690874270262879615725980444,105957920863057474099182914788655398963074431134330190610867793547,5247093211824407657929680589255541087526406800969713241893860,778598504458563818656359891825423574997279136795688787513077,-6872049719650519674124804183,-212000610676511796324970190628249455558041680292476426435795268807889118008457016769923199409,64371068497790760257907166960,1985827575200550160738831582740323441445954778358542336791763416676646233035033781930764103927,195745,14,6⟩
private def box128129a1 := curve128129a1.asBox
private theorem pass128129a1 : window curve128129a1 box128129a1 qs29 0 7=true := by decide +kernel
private theorem no128129a1 {u v:ℤ} : ¬ Parameters curve128129a1 u v := by
  apply misses (b:=box128129a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128129a1
private def shape128129o0 : Shape 128129:=doubleShape curve128129a0 curve128129a1 17 7537 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no128129a0 no128129a1
private def shape128129o1 : Shape 128129:=badShape 128129 17 23886655 39152608 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic128129 : PowerfulEuclid.Cube.Primitive.SquareGoal 128129:=squareGoal (by decide +kernel) (clearNorm 128129 17 (by norm_num) (by decide) (by decide) [shape128129o0,shape128129o1] (by decide +kernel))
private def curve128257a0 : Chart := ⟨128257,43493588,14768793,1604267129891,23394166,10580036180030928,-641717453732,-9357821,4897,-20724517257952342221,22745,-96258759451118240518,195599,20,3⟩
private def box128257a0 := curve128257a0.asBox
private theorem pass128257a0 : window curve128257a0 box128257a0 qs29 0 4=true := by decide +kernel
private theorem no128257a0 {u v:ℤ} : ¬ Parameters curve128257a0 u v := by
  apply misses (b:=box128257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128257a0
private def shape128257o0 : Shape 128257:=primeShape curve128257a0 (by
  constructor
  · change Nat.Prime 128257;norm_num
  · decide +kernel) no128257a0
theorem viaConic128257 : PowerfulEuclid.Cube.Primitive.SquareGoal 128257:=squareGoal (by decide +kernel) (clearNorm 128257 128257 (by norm_num) (by decide) (by decide) [shape128257o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,13,47,3,5,7,3,0,19,3,0,31,3,0,5,3,0,0,3,5,263,3,0,0,3,11,7,3,29,5,3,0]
private def accepted : List ℕ:=[127873,127921,127969,128017,128033,128113,128129,128257]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7985+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7985 {b : ℕ} (lo : 127761≤b) (hi : b<128273) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7985,by omega⟩
  have eq : 16*(7985+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic127873
  · exact viaConic127921
  · exact viaConic127969
  · exact viaConic128017
  · exact viaConic128033
  · exact viaConic128113
  · exact viaConic128129
  · exact viaConic128257
#print axioms conicRange7985
end PrimeQuartic191889.AllSmall
