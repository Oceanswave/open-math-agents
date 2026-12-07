import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve103841a0 : Chart := ⟨103841,18475985,27898936,20382482871,1746605680,75053249168815,-9671880388,-828798009,565,-20122029298710141,-1719,61220828963686252,229166,17,9⟩
private def box103841a0 := curve103841a0.asBox
private theorem pass103841a0 : window curve103841a0 box103841a0 qs29 0 10=true := by decide +kernel
private theorem no103841a0 {u v:ℤ} : ¬ Parameters curve103841a0 u v := by
  apply misses (b:=box103841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103841a0
private def shape103841o0 : Shape 103841:=primeShape curve103841a0 (by
  constructor
  · change Nat.Prime 103841;norm_num
  · decide +kernel) no103841a0
theorem viaConic103841 : PowerfulEuclid.Cube.Primitive.SquareGoal 103841:=squareGoal (by decide +kernel) (clearNorm 103841 103841 (by norm_num) (by decide) (by decide) [shape103841o0] (by decide +kernel))
private def curve103889a0 : Chart := ⟨103889,26178865,20879012,219111682162621,26477476356096,998114418380900779,98232526540033,11870427779989,-45352,-20293948525740113960533,308835,138196366046634064539628,229087,35,3⟩
private def box103889a0 := curve103889a0.asBox
private theorem pass103889a0 : window curve103889a0 box103889a0 qs29 0 4=true := by decide +kernel
private theorem no103889a0 {u v:ℤ} : ¬ Parameters curve103889a0 u v := by
  apply misses (b:=box103889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103889a0
private def shape103889o0 : Shape 103889:=primeShape curve103889a0 (by
  constructor
  · change Nat.Prime 103889;norm_num
  · decide +kernel) no103889a0
theorem viaConic103889 : PowerfulEuclid.Cube.Primitive.SquareGoal 103889:=squareGoal (by decide +kernel) (clearNorm 103889 103889 (by norm_num) (by decide) (by decide) [shape103889o0] (by decide +kernel))
private def curve103921a0 : Chart := ⟨103921,8706456,32349655,216144254851558508674288763,6600672838503512915470290,560415459191748141850559045958,57297754463578345481653065,1749774620911039985390777,-66925269425,-9942466600174030034658709143920897059489,136937275059,20343500971911877037984549843012817999922,229034,22,9⟩
private def box103921a0 := curve103921a0.asBox
private theorem pass103921a0 : window curve103921a0 box103921a0 qs29 0 10=true := by decide +kernel
private theorem no103921a0 {u v:ℤ} : ¬ Parameters curve103921a0 u v := by
  apply misses (b:=box103921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103921a0
private def curve103921a1 : Chart := ⟨103921,8706456,32349655,955584752335917491230606842080762287171,29181568332444209115970898702363749650,2477629575333613313806637251121407672757586,85343998153879578961340706353788927186,2606227974864077575237140514059180631,63717575215564727,14099359691894416441156489114030133579907091003185997365759,556726848271481525,123191945979716068620741045212207704458608470086364194509588,229034,41,5⟩
private def box103921a1 := curve103921a1.asBox
private theorem pass103921a1 : window curve103921a1 box103921a1 qs29 0 6=true := by decide +kernel
private theorem no103921a1 {u v:ℤ} : ¬ Parameters curve103921a1 u v := by
  apply misses (b:=box103921a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103921a1
private def shape103921o0 : Shape 103921:=doubleShape curve103921a0 curve103921a1 17 6113 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no103921a0 no103921a1
private def shape103921o1 : Shape 103921:=badShape 103921 17 11921481 31307840 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic103921 : PowerfulEuclid.Cube.Primitive.SquareGoal 103921:=squareGoal (by decide +kernel) (clearNorm 103921 17 (by norm_num) (by decide) (by decide) [shape103921o0,shape103921o1] (by decide +kernel))
private def curve103969a0 : Chart := ⟨103969,33032015,5722272,7936622520210910396,45345680125994285,45568620233349119630595,1192829666499653787,6815200340465776,7852541,53779752381183457698195582187,66391809,454698045913905743052876863324,228955,41,2⟩
private def box103969a0 := curve103969a0.asBox
private theorem pass103969a0 : window curve103969a0 box103969a0 qs29 0 3=true := by decide +kernel
private theorem no103969a0 {u v:ℤ} : ¬ Parameters curve103969a0 u v := by
  apply misses (b:=box103969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass103969a0
private def shape103969o0 : Shape 103969:=primeShape curve103969a0 (by
  constructor
  · change Nat.Prime 103969;norm_num
  · decide +kernel) no103969a0
theorem viaConic103969 : PowerfulEuclid.Cube.Primitive.SquareGoal 103969:=squareGoal (by decide +kernel) (clearNorm 103969 103969 (by norm_num) (by decide) (by decide) [shape103969o0] (by decide +kernel))
private def curve104033a0 : Chart := ⟨104033,32472151,8455444,1152470038759683787,278322213426625,6566861364417721175812,18924233503713892,4570213870223,9611000,1036370588523602686074461397,13713267,1478725064131859269176596714,228849,10,9⟩
private def box104033a0 := curve104033a0.asBox
private theorem pass104033a0 : window curve104033a0 box104033a0 qs29 0 10=true := by decide +kernel
private theorem no104033a0 {u v:ℤ} : ¬ Parameters curve104033a0 u v := by
  apply misses (b:=box104033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104033a0
private def shape104033o0 : Shape 104033:=primeShape curve104033a0 (by
  constructor
  · change Nat.Prime 104033;norm_num
  · decide +kernel) no104033a0
theorem viaConic104033 : PowerfulEuclid.Cube.Primitive.SquareGoal 104033:=squareGoal (by decide +kernel) (clearNorm 104033 104033 (by norm_num) (by decide) (by decide) [shape104033o0] (by decide +kernel))
private def curve104113a0 : Chart := ⟨104113,33368516,3882879,9778748647165238132,348396140517621625,56216734308864746823222,3168759458147970487,112896200248228768,17028414,310202864215180618034979929149,-44067497,-802767878922480933322071211261,228717,15,5⟩
private def box104113a0 := curve104113a0.asBox
private theorem pass104113a0 : window curve104113a0 box104113a0 qs29 0 6=true := by decide +kernel
private theorem no104113a0 {u v:ℤ} : ¬ Parameters curve104113a0 u v := by
  apply misses (b:=box104113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104113a0
private def shape104113o0 : Shape 104113:=primeShape curve104113a0 (by
  constructor
  · change Nat.Prime 104113;norm_num
  · decide +kernel) no104113a0
theorem viaConic104113 : PowerfulEuclid.Cube.Primitive.SquareGoal 104113:=squareGoal (by decide +kernel) (clearNorm 104113 104113 (by norm_num) (by decide) (by decide) [shape104113o0] (by decide +kernel))
private def curve104161a0 : Chart := ⟨104161,30444841,14255100,20705263446398039,762070335053264,112180236069227229675,3128148068186676,115133470896935,-19698,-333845113512620618361911,-2109203,-35747137524426842629241434,228638,12,9⟩
private def box104161a0 := curve104161a0.asBox
private theorem pass104161a0 : window curve104161a0 box104161a0 qs29 0 10=true := by decide +kernel
private theorem no104161a0 {u v:ℤ} : ¬ Parameters curve104161a0 u v := by
  apply misses (b:=box104161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass104161a0
private def shape104161o0 : Shape 104161:=primeShape curve104161a0 (by
  constructor
  · change Nat.Prime 104161;norm_num
  · decide +kernel) no104161a0
theorem viaConic104161 : PowerfulEuclid.Cube.Primitive.SquareGoal 104161:=squareGoal (by decide +kernel) (clearNorm 104161 104161 (by norm_num) (by decide) (by decide) [shape104161o0] (by decide +kernel))
private def ws : Array ℕ:=#[11,3,47,5,3,157,271,3,5,0,3,7,0,3,0,23,3,0,5,3,43,0,3,5,29,3,0,31,3,0,19,3]
private def accepted : List ℕ:=[103841,103889,103921,103969,104033,104113,104161]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6481+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6481 {b : ℕ} (lo : 103697≤b) (hi : b<104209) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6481,by omega⟩
  have eq : 16*(6481+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic103841
  · exact viaConic103889
  · exact viaConic103921
  · exact viaConic103969
  · exact viaConic104033
  · exact viaConic104113
  · exact viaConic104161
#print axioms conicRange6481
end PrimeQuartic191889.AllSmall
