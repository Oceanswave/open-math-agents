import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve98081a0 : Chart := ⟨98081,26848600,14922479,776510432009,114116612500,3632433982392040,32184372530,4729841889,7619,1147079333762660053,8173,1230486861115923430,239188,15,9⟩
private def box98081a0 := curve98081a0.asBox
private theorem pass98081a0 : window curve98081a0 box98081a0 qs29 0 10=true := by decide +kernel
private theorem no98081a0 {u v:ℤ} : ¬ Parameters curve98081a0 u v := by
  apply misses (b:=box98081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98081a0
private def shape98081o0 : Shape 98081:=primeShape curve98081a0 (by
  constructor
  · change Nat.Prime 98081;norm_num
  · decide +kernel) no98081a0
theorem viaConic98081 : PowerfulEuclid.Cube.Primitive.SquareGoal 98081:=squareGoal (by decide +kernel) (clearNorm 98081 98081 (by norm_num) (by decide) (by decide) [shape98081o0] (by decide +kernel))
private def shape98113o0 : Shape 98113:=badShape 98113 41 3525156 30529081 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve98113a0 : Chart := ⟨98113,26216036,16036551,87074406456857802408919747031129580400217,44768234848358105625593253631963942316446,145603454275554297997592456317119257035249908,-32006936441842579940517558865070330063916,-16455972606770817305264596615609864681855,877546748890904258,-46967292409619744230670252436024491344058441514589238968064471,281513360708445079,-15066912784212290133056698902266140245662776849838739911252745,239129,52,8⟩
private def box98113a0 := curve98113a0.asBox
private theorem pass98113a0 : window curve98113a0 box98113a0 qs29 0 9=true := by decide +kernel
private theorem no98113a0 {u v:ℤ} : ¬ Parameters curve98113a0 u v := by
  apply misses (b:=box98113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98113a0
private def curve98113a1 : Chart := ⟨98113,26216036,16036551,77258255927015496210599896920670086793032547847902161403114481,39721381816457997407878346467580991227934478849682641868741798,129189154333969630832182821070224493589719982290475727039349052976,32727530708602361184733492275775298264715318362352686688202295,16826457283922111624799404531354625023839792433557547901277531,12325996476481983751879246181,674553552399148735590436949183811342396741614096162019185071166401348795544844849183005693453,-130924563007078668192491977620,-7164988992268285821146608417863816956395318721888686048696189106052145259052022560766354245281,239129,46,9⟩
private def box98113a1 := curve98113a1.asBox
private theorem pass98113a1 : window curve98113a1 box98113a1 qs29 0 10=true := by decide +kernel
private theorem no98113a1 {u v:ℤ} : ¬ Parameters curve98113a1 u v := by
  apply misses (b:=box98113a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98113a1
private def shape98113o1 : Shape 98113:=doubleShape curve98113a0 curve98113a1 41 2393 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no98113a0 no98113a1
theorem viaConic98113 : PowerfulEuclid.Cube.Primitive.SquareGoal 98113:=squareGoal (by decide +kernel) (clearNorm 98113 41 (by norm_num) (by decide) (by decide) [shape98113o0,shape98113o1] (by decide +kernel))
private def curve98129a0 : Chart := ⟨98129,21290033,22173140,21594347379,1882384,99629698855195,-162314608,-14149,-8,5990958737865,2329,-1744117862560948,239100,16,9⟩
private def box98129a0 := curve98129a0.asBox
private theorem pass98129a0 : window curve98129a0 box98129a0 qs29 0 10=true := by decide +kernel
private theorem no98129a0 {u v:ℤ} : ¬ Parameters curve98129a0 u v := by
  apply misses (b:=box98129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98129a0
private def shape98129o0 : Shape 98129:=primeShape curve98129a0 (by
  constructor
  · change Nat.Prime 98129;norm_num
  · decide +kernel) no98129a0
theorem viaConic98129 : PowerfulEuclid.Cube.Primitive.SquareGoal 98129:=squareGoal (by decide +kernel) (clearNorm 98129 98129 (by norm_num) (by decide) (by decide) [shape98129o0] (by decide +kernel))
private def curve98257a0 : Chart := ⟨98257,30509063,4220568,437373288,30509063,2386463498029,-125386487,-8746360,13,-8893989810440,-427,292133357619837,238866,15,6⟩
private def box98257a0 := curve98257a0.asBox
private theorem pass98257a0 : window curve98257a0 box98257a0 qs29 0 7=true := by decide +kernel
private theorem no98257a0 {u v:ℤ} : ¬ Parameters curve98257a0 u v := by
  apply misses (b:=box98257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98257a0
private def shape98257o0 : Shape 98257:=primeShape curve98257a0 (by
  constructor
  · change Nat.Prime 98257;norm_num
  · decide +kernel) no98257a0
theorem viaConic98257 : PowerfulEuclid.Cube.Primitive.SquareGoal 98257:=squareGoal (by decide +kernel) (clearNorm 98257 98257 (by norm_num) (by decide) (by decide) [shape98257o0] (by decide +kernel))
private def curve98321a0 : Chart := ⟨98321,28587431,11542520,8549147509044119,41801682255889,45619032590493056480,-3881448764433924,-18978627725365,-918980,19033698178656671693870991,-609331,12620320730482761779253199,238750,14,8⟩
private def box98321a0 := curve98321a0.asBox
private theorem pass98321a0 : window curve98321a0 box98321a0 qs29 0 9=true := by decide +kernel
private theorem no98321a0 {u v:ℤ} : ¬ Parameters curve98321a0 u v := by
  apply misses (b:=box98321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98321a0
private def shape98321o0 : Shape 98321:=primeShape curve98321a0 (by
  constructor
  · change Nat.Prime 98321;norm_num
  · decide +kernel) no98321a0
theorem viaConic98321 : PowerfulEuclid.Cube.Primitive.SquareGoal 98321:=squareGoal (by decide +kernel) (clearNorm 98321 98321 (by norm_num) (by decide) (by decide) [shape98321o0] (by decide +kernel))
private def curve98369a0 : Chart := ⟨98369,30288697,5870140,26710233304895960231,582321361779795861,146342698642060237736180,-5108461284513479475,-111371776421435554,-26343876,737332127707451604950549038517,85618217,-2396346768073471953392673950063,238662,15,6⟩
private def box98369a0 := curve98369a0.asBox
private theorem pass98369a0 : window curve98369a0 box98369a0 qs29 0 7=true := by decide +kernel
private theorem no98369a0 {u v:ℤ} : ¬ Parameters curve98369a0 u v := by
  apply misses (b:=box98369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98369a0
private def shape98369o0 : Shape 98369:=primeShape curve98369a0 (by
  constructor
  · change Nat.Prime 98369;norm_num
  · decide +kernel) no98369a0
theorem viaConic98369 : PowerfulEuclid.Cube.Primitive.SquareGoal 98369:=squareGoal (by decide +kernel) (clearNorm 98369 98369 (by norm_num) (by decide) (by decide) [shape98369o0] (by decide +kernel))
private def curve98561a0 : Chart := ⟨98561,30419620,5665241,1026774220113956737,187879737604418496,5367570189113826502214,158005450880149304,28911928318706305,-9366291,-7736463704599071775839128738,-9731218,-8037889796349608404045709735,238313,14,8⟩
private def box98561a0 := curve98561a0.asBox
private theorem pass98561a0 : window curve98561a0 box98561a0 qs29 0 9=true := by decide +kernel
private theorem no98561a0 {u v:ℤ} : ¬ Parameters curve98561a0 u v := by
  apply misses (b:=box98561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98561a0
private def shape98561o0 : Shape 98561:=primeShape curve98561a0 (by
  constructor
  · change Nat.Prime 98561;norm_num
  · decide +kernel) no98561a0
theorem viaConic98561 : PowerfulEuclid.Cube.Primitive.SquareGoal 98561:=squareGoal (by decide +kernel) (clearNorm 98561 98561 (by norm_num) (by decide) (by decide) [shape98561o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,0,0,3,7,31,3,53,5,3,0,7,3,5,0,3,59,0,3,19,11,3,13,5,3,7,29,3,5,0]
private def accepted : List ℕ:=[98081,98113,98129,98257,98321,98369,98561]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6129+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6129 {b : ℕ} (lo : 98065≤b) (hi : b<98577) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6129,by omega⟩
  have eq : 16*(6129+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic98081
  · exact viaConic98113
  · exact viaConic98129
  · exact viaConic98257
  · exact viaConic98321
  · exact viaConic98369
  · exact viaConic98561
#print axioms conicRange6129
end PrimeQuartic191889.AllSmall
