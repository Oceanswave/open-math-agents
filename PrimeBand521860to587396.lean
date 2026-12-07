import PrimeDiv521860x1024
import PrimeDiv522884x1024
import PrimeDiv523908x1024
import PrimeDiv524932x1024
import PrimeDiv525956x1024
import PrimeDiv526980x1024
import PrimeDiv528004x1024
import PrimeDiv529028x1024
import PrimeDiv530052x1024
import PrimeDiv531076x1024
import PrimeDiv532100x1024
import PrimeDiv533124x1024
import PrimeDiv534148x1024
import PrimeDiv535172x1024
import PrimeDiv536196x1024
import PrimeDiv537220x1024
import PrimeDiv538244x1024
import PrimeDiv539268x1024
import PrimeDiv540292x1024
import PrimeDiv541316x1024
import PrimeDiv542340x1024
import PrimeDiv543364x1024
import PrimeDiv544388x1024
import PrimeDiv545412x1024
import PrimeDiv546436x1024
import PrimeDiv547460x1024
import PrimeDiv548484x1024
import PrimeDiv549508x1024
import PrimeDiv550532x1024
import PrimeDiv551556x1024
import PrimeDiv552580x1024
import PrimeDiv553604x1024
import PrimeDiv554628x1024
import PrimeDiv555652x1024
import PrimeDiv556676x1024
import PrimeDiv557700x1024
import PrimeDiv558724x1024
import PrimeDiv559748x1024
import PrimeDiv560772x1024
import PrimeDiv561796x1024
import PrimeDiv562820x1024
import PrimeDiv563844x1024
import PrimeDiv564868x1024
import PrimeDiv565892x1024
import PrimeDiv566916x1024
import PrimeDiv567940x1024
import PrimeDiv568964x1024
import PrimeDiv569988x1024
import PrimeDiv571012x1024
import PrimeDiv572036x1024
import PrimeDiv573060x1024
import PrimeDiv574084x1024
import PrimeDiv575108x1024
import PrimeDiv576132x1024
import PrimeDiv577156x1024
import PrimeDiv578180x1024
import PrimeDiv579204x1024
import PrimeDiv580228x1024
import PrimeDiv581252x1024
import PrimeDiv582276x1024
import PrimeDiv583300x1024
import PrimeDiv584324x1024
import PrimeDiv585348x1024
import PrimeDiv586372x1024

namespace PowerfulEuclid.PrimeFactorBound
theorem range4174881to4191265 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4174881≤p) (hi : p<4191265) : Excludes 5687575723 p := by
  by_cases h : p<4183073
  · exact excludes521860 prime mod lo h
  · exact excludes522884 prime mod (by omega) hi
theorem range4191265to4207649 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4191265≤p) (hi : p<4207649) : Excludes 5687575723 p := by
  by_cases h : p<4199457
  · exact excludes523908 prime mod lo h
  · exact excludes524932 prime mod (by omega) hi
theorem range4174881to4207649 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4174881≤p) (hi : p<4207649) : Excludes 5687575723 p := by
  by_cases h : p<4191265
  · exact range4174881to4191265 prime mod lo h
  · exact range4191265to4207649 prime mod (by omega) hi
theorem range4207649to4224033 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4207649≤p) (hi : p<4224033) : Excludes 5687575723 p := by
  by_cases h : p<4215841
  · exact excludes525956 prime mod lo h
  · exact excludes526980 prime mod (by omega) hi
theorem range4224033to4240417 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4224033≤p) (hi : p<4240417) : Excludes 5687575723 p := by
  by_cases h : p<4232225
  · exact excludes528004 prime mod lo h
  · exact excludes529028 prime mod (by omega) hi
theorem range4207649to4240417 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4207649≤p) (hi : p<4240417) : Excludes 5687575723 p := by
  by_cases h : p<4224033
  · exact range4207649to4224033 prime mod lo h
  · exact range4224033to4240417 prime mod (by omega) hi
theorem range4174881to4240417 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4174881≤p) (hi : p<4240417) : Excludes 5687575723 p := by
  by_cases h : p<4207649
  · exact range4174881to4207649 prime mod lo h
  · exact range4207649to4240417 prime mod (by omega) hi
theorem range4240417to4256801 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4240417≤p) (hi : p<4256801) : Excludes 5687575723 p := by
  by_cases h : p<4248609
  · exact excludes530052 prime mod lo h
  · exact excludes531076 prime mod (by omega) hi
theorem range4256801to4273185 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4256801≤p) (hi : p<4273185) : Excludes 5687575723 p := by
  by_cases h : p<4264993
  · exact excludes532100 prime mod lo h
  · exact excludes533124 prime mod (by omega) hi
theorem range4240417to4273185 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4240417≤p) (hi : p<4273185) : Excludes 5687575723 p := by
  by_cases h : p<4256801
  · exact range4240417to4256801 prime mod lo h
  · exact range4256801to4273185 prime mod (by omega) hi
theorem range4273185to4289569 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4273185≤p) (hi : p<4289569) : Excludes 5687575723 p := by
  by_cases h : p<4281377
  · exact excludes534148 prime mod lo h
  · exact excludes535172 prime mod (by omega) hi
theorem range4289569to4305953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4289569≤p) (hi : p<4305953) : Excludes 5687575723 p := by
  by_cases h : p<4297761
  · exact excludes536196 prime mod lo h
  · exact excludes537220 prime mod (by omega) hi
theorem range4273185to4305953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4273185≤p) (hi : p<4305953) : Excludes 5687575723 p := by
  by_cases h : p<4289569
  · exact range4273185to4289569 prime mod lo h
  · exact range4289569to4305953 prime mod (by omega) hi
theorem range4240417to4305953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4240417≤p) (hi : p<4305953) : Excludes 5687575723 p := by
  by_cases h : p<4273185
  · exact range4240417to4273185 prime mod lo h
  · exact range4273185to4305953 prime mod (by omega) hi
theorem range4174881to4305953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4174881≤p) (hi : p<4305953) : Excludes 5687575723 p := by
  by_cases h : p<4240417
  · exact range4174881to4240417 prime mod lo h
  · exact range4240417to4305953 prime mod (by omega) hi
theorem range4305953to4322337 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4305953≤p) (hi : p<4322337) : Excludes 5687575723 p := by
  by_cases h : p<4314145
  · exact excludes538244 prime mod lo h
  · exact excludes539268 prime mod (by omega) hi
theorem range4322337to4338721 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4322337≤p) (hi : p<4338721) : Excludes 5687575723 p := by
  by_cases h : p<4330529
  · exact excludes540292 prime mod lo h
  · exact excludes541316 prime mod (by omega) hi
theorem range4305953to4338721 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4305953≤p) (hi : p<4338721) : Excludes 5687575723 p := by
  by_cases h : p<4322337
  · exact range4305953to4322337 prime mod lo h
  · exact range4322337to4338721 prime mod (by omega) hi
theorem range4338721to4355105 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4338721≤p) (hi : p<4355105) : Excludes 5687575723 p := by
  by_cases h : p<4346913
  · exact excludes542340 prime mod lo h
  · exact excludes543364 prime mod (by omega) hi
theorem range4355105to4371489 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4355105≤p) (hi : p<4371489) : Excludes 5687575723 p := by
  by_cases h : p<4363297
  · exact excludes544388 prime mod lo h
  · exact excludes545412 prime mod (by omega) hi
theorem range4338721to4371489 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4338721≤p) (hi : p<4371489) : Excludes 5687575723 p := by
  by_cases h : p<4355105
  · exact range4338721to4355105 prime mod lo h
  · exact range4355105to4371489 prime mod (by omega) hi
theorem range4305953to4371489 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4305953≤p) (hi : p<4371489) : Excludes 5687575723 p := by
  by_cases h : p<4338721
  · exact range4305953to4338721 prime mod lo h
  · exact range4338721to4371489 prime mod (by omega) hi
theorem range4371489to4387873 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4371489≤p) (hi : p<4387873) : Excludes 5687575723 p := by
  by_cases h : p<4379681
  · exact excludes546436 prime mod lo h
  · exact excludes547460 prime mod (by omega) hi
theorem range4387873to4404257 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4387873≤p) (hi : p<4404257) : Excludes 5687575723 p := by
  by_cases h : p<4396065
  · exact excludes548484 prime mod lo h
  · exact excludes549508 prime mod (by omega) hi
theorem range4371489to4404257 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4371489≤p) (hi : p<4404257) : Excludes 5687575723 p := by
  by_cases h : p<4387873
  · exact range4371489to4387873 prime mod lo h
  · exact range4387873to4404257 prime mod (by omega) hi
theorem range4404257to4420641 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4404257≤p) (hi : p<4420641) : Excludes 5687575723 p := by
  by_cases h : p<4412449
  · exact excludes550532 prime mod lo h
  · exact excludes551556 prime mod (by omega) hi
theorem range4420641to4437025 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4420641≤p) (hi : p<4437025) : Excludes 5687575723 p := by
  by_cases h : p<4428833
  · exact excludes552580 prime mod lo h
  · exact excludes553604 prime mod (by omega) hi
theorem range4404257to4437025 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4404257≤p) (hi : p<4437025) : Excludes 5687575723 p := by
  by_cases h : p<4420641
  · exact range4404257to4420641 prime mod lo h
  · exact range4420641to4437025 prime mod (by omega) hi
theorem range4371489to4437025 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4371489≤p) (hi : p<4437025) : Excludes 5687575723 p := by
  by_cases h : p<4404257
  · exact range4371489to4404257 prime mod lo h
  · exact range4404257to4437025 prime mod (by omega) hi
theorem range4305953to4437025 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4305953≤p) (hi : p<4437025) : Excludes 5687575723 p := by
  by_cases h : p<4371489
  · exact range4305953to4371489 prime mod lo h
  · exact range4371489to4437025 prime mod (by omega) hi
theorem range4174881to4437025 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4174881≤p) (hi : p<4437025) : Excludes 5687575723 p := by
  by_cases h : p<4305953
  · exact range4174881to4305953 prime mod lo h
  · exact range4305953to4437025 prime mod (by omega) hi
theorem range4437025to4453409 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4437025≤p) (hi : p<4453409) : Excludes 5687575723 p := by
  by_cases h : p<4445217
  · exact excludes554628 prime mod lo h
  · exact excludes555652 prime mod (by omega) hi
theorem range4453409to4469793 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4453409≤p) (hi : p<4469793) : Excludes 5687575723 p := by
  by_cases h : p<4461601
  · exact excludes556676 prime mod lo h
  · exact excludes557700 prime mod (by omega) hi
theorem range4437025to4469793 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4437025≤p) (hi : p<4469793) : Excludes 5687575723 p := by
  by_cases h : p<4453409
  · exact range4437025to4453409 prime mod lo h
  · exact range4453409to4469793 prime mod (by omega) hi
theorem range4469793to4486177 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4469793≤p) (hi : p<4486177) : Excludes 5687575723 p := by
  by_cases h : p<4477985
  · exact excludes558724 prime mod lo h
  · exact excludes559748 prime mod (by omega) hi
theorem range4486177to4502561 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4486177≤p) (hi : p<4502561) : Excludes 5687575723 p := by
  by_cases h : p<4494369
  · exact excludes560772 prime mod lo h
  · exact excludes561796 prime mod (by omega) hi
theorem range4469793to4502561 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4469793≤p) (hi : p<4502561) : Excludes 5687575723 p := by
  by_cases h : p<4486177
  · exact range4469793to4486177 prime mod lo h
  · exact range4486177to4502561 prime mod (by omega) hi
theorem range4437025to4502561 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4437025≤p) (hi : p<4502561) : Excludes 5687575723 p := by
  by_cases h : p<4469793
  · exact range4437025to4469793 prime mod lo h
  · exact range4469793to4502561 prime mod (by omega) hi
theorem range4502561to4518945 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4502561≤p) (hi : p<4518945) : Excludes 5687575723 p := by
  by_cases h : p<4510753
  · exact excludes562820 prime mod lo h
  · exact excludes563844 prime mod (by omega) hi
theorem range4518945to4535329 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4518945≤p) (hi : p<4535329) : Excludes 5687575723 p := by
  by_cases h : p<4527137
  · exact excludes564868 prime mod lo h
  · exact excludes565892 prime mod (by omega) hi
theorem range4502561to4535329 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4502561≤p) (hi : p<4535329) : Excludes 5687575723 p := by
  by_cases h : p<4518945
  · exact range4502561to4518945 prime mod lo h
  · exact range4518945to4535329 prime mod (by omega) hi
theorem range4535329to4551713 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4535329≤p) (hi : p<4551713) : Excludes 5687575723 p := by
  by_cases h : p<4543521
  · exact excludes566916 prime mod lo h
  · exact excludes567940 prime mod (by omega) hi
theorem range4551713to4568097 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4551713≤p) (hi : p<4568097) : Excludes 5687575723 p := by
  by_cases h : p<4559905
  · exact excludes568964 prime mod lo h
  · exact excludes569988 prime mod (by omega) hi
theorem range4535329to4568097 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4535329≤p) (hi : p<4568097) : Excludes 5687575723 p := by
  by_cases h : p<4551713
  · exact range4535329to4551713 prime mod lo h
  · exact range4551713to4568097 prime mod (by omega) hi
theorem range4502561to4568097 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4502561≤p) (hi : p<4568097) : Excludes 5687575723 p := by
  by_cases h : p<4535329
  · exact range4502561to4535329 prime mod lo h
  · exact range4535329to4568097 prime mod (by omega) hi
theorem range4437025to4568097 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4437025≤p) (hi : p<4568097) : Excludes 5687575723 p := by
  by_cases h : p<4502561
  · exact range4437025to4502561 prime mod lo h
  · exact range4502561to4568097 prime mod (by omega) hi
theorem range4568097to4584481 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4568097≤p) (hi : p<4584481) : Excludes 5687575723 p := by
  by_cases h : p<4576289
  · exact excludes571012 prime mod lo h
  · exact excludes572036 prime mod (by omega) hi
theorem range4584481to4600865 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4584481≤p) (hi : p<4600865) : Excludes 5687575723 p := by
  by_cases h : p<4592673
  · exact excludes573060 prime mod lo h
  · exact excludes574084 prime mod (by omega) hi
theorem range4568097to4600865 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4568097≤p) (hi : p<4600865) : Excludes 5687575723 p := by
  by_cases h : p<4584481
  · exact range4568097to4584481 prime mod lo h
  · exact range4584481to4600865 prime mod (by omega) hi
theorem range4600865to4617249 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4600865≤p) (hi : p<4617249) : Excludes 5687575723 p := by
  by_cases h : p<4609057
  · exact excludes575108 prime mod lo h
  · exact excludes576132 prime mod (by omega) hi
theorem range4617249to4633633 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4617249≤p) (hi : p<4633633) : Excludes 5687575723 p := by
  by_cases h : p<4625441
  · exact excludes577156 prime mod lo h
  · exact excludes578180 prime mod (by omega) hi
theorem range4600865to4633633 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4600865≤p) (hi : p<4633633) : Excludes 5687575723 p := by
  by_cases h : p<4617249
  · exact range4600865to4617249 prime mod lo h
  · exact range4617249to4633633 prime mod (by omega) hi
theorem range4568097to4633633 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4568097≤p) (hi : p<4633633) : Excludes 5687575723 p := by
  by_cases h : p<4600865
  · exact range4568097to4600865 prime mod lo h
  · exact range4600865to4633633 prime mod (by omega) hi
theorem range4633633to4650017 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4633633≤p) (hi : p<4650017) : Excludes 5687575723 p := by
  by_cases h : p<4641825
  · exact excludes579204 prime mod lo h
  · exact excludes580228 prime mod (by omega) hi
theorem range4650017to4666401 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4650017≤p) (hi : p<4666401) : Excludes 5687575723 p := by
  by_cases h : p<4658209
  · exact excludes581252 prime mod lo h
  · exact excludes582276 prime mod (by omega) hi
theorem range4633633to4666401 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4633633≤p) (hi : p<4666401) : Excludes 5687575723 p := by
  by_cases h : p<4650017
  · exact range4633633to4650017 prime mod lo h
  · exact range4650017to4666401 prime mod (by omega) hi
theorem range4666401to4682785 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4666401≤p) (hi : p<4682785) : Excludes 5687575723 p := by
  by_cases h : p<4674593
  · exact excludes583300 prime mod lo h
  · exact excludes584324 prime mod (by omega) hi
theorem range4682785to4699169 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4682785≤p) (hi : p<4699169) : Excludes 5687575723 p := by
  by_cases h : p<4690977
  · exact excludes585348 prime mod lo h
  · exact excludes586372 prime mod (by omega) hi
theorem range4666401to4699169 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4666401≤p) (hi : p<4699169) : Excludes 5687575723 p := by
  by_cases h : p<4682785
  · exact range4666401to4682785 prime mod lo h
  · exact range4682785to4699169 prime mod (by omega) hi
theorem range4633633to4699169 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4633633≤p) (hi : p<4699169) : Excludes 5687575723 p := by
  by_cases h : p<4666401
  · exact range4633633to4666401 prime mod lo h
  · exact range4666401to4699169 prime mod (by omega) hi
theorem range4568097to4699169 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4568097≤p) (hi : p<4699169) : Excludes 5687575723 p := by
  by_cases h : p<4633633
  · exact range4568097to4633633 prime mod lo h
  · exact range4633633to4699169 prime mod (by omega) hi
theorem range4437025to4699169 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4437025≤p) (hi : p<4699169) : Excludes 5687575723 p := by
  by_cases h : p<4568097
  · exact range4437025to4568097 prime mod lo h
  · exact range4568097to4699169 prime mod (by omega) hi
theorem range4174881to4699169 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4174881≤p) (hi : p<4699169) : Excludes 5687575723 p := by
  by_cases h : p<4437025
  · exact range4174881to4437025 prime mod lo h
  · exact range4437025to4699169 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
