import RunBoundaryTotals
import VerifiedRunColumns
import PureRunBoundary29
import PureRunBoundary30
import PureRunBoundary31
import PureRunBoundary32
import PureRunBoundary33
import PureRunBoundary34
import PureRunBoundary35
import PureRunBoundary36
import PureRunBoundary37
import PureRunBoundary38
import PureRunBoundary39
import PureRunBoundary40
import PureRunBoundary41
import PureRunBoundary42
import PureRunBoundary43
import PureRunBoundary44
import PureRunBoundary45
import PureRunBoundary46
import PureRunBoundary47
import PureRunBoundary48
import PureRunBoundary49
import PureRunBoundary50
import PureRunBoundary51
import PureRunBoundary52
import PureRunBoundary53
import PureRunBoundary54
import PureRunBoundary55
import PureRunBoundary56
import PureRunBoundary57
import PureRunBoundary58
import PureRunBoundary59
import PureRunBoundary60
import PureRunBoundary61
import PureRunBoundary62
import PureRunBoundary63
import PureRunBoundary64
import OneCompleteRunMask
import AdjacentMaskRow81
import AdjacentMaskRow82
import AdjacentMaskRow83
import AdjacentMaskRow84
import AdjacentMaskRow85
import AdjacentMaskRow86
import AdjacentMaskRow87
import AdjacentMaskRow88
import AdjacentMaskRow145
import AdjacentMaskRow146
import AdjacentMaskRow147
import AdjacentMaskRow148
import AdjacentMaskRow149
import AdjacentMaskRow150
import AdjacentMaskRow151
import AdjacentMaskRow152
namespace FourthKernel.RunStatistics.AdjacentColumnCounts240
open Finset FourthKernel.ResidueCensus
set_option maxRecDepth 45000
set_option maxHeartbeats 100000000
def extra:List (ℕ×ℕ):=[(45,2279688),(126,2279688),(190,2279688),(46,2581434),(127,2581434),(191,2581434),(47,2910888),(128,2910888),(192,2910888),(48,3279372),(129,3279372),(193,3279372),(49,3689628),(130,3689628),(194,3689628),(50,4159720),(131,4159720),(195,4159720),(51,4691949),(132,4691949),(196,4691949),(52,5296734),(133,5296734),(197,5296734),(53,5958365),(134,5958365),(198,5958365),(54,6657320),(135,6657320),(199,6657320),(55,7402489),(136,7402489),(200,7402489),(56,8196780),(137,8196780),(201,8196780),(57,9053451),(138,9053451),(202,9053451),(58,9972357),(139,9972357),(203,9972357),(59,10957570),(140,10957570),(204,10957570),(60,12018305),(141,12018305),(205,12018305),(61,13147463),(142,13147463),(206,13147463),(62,14343367),(143,14343367),(207,14343367),(63,15619477),(144,15619477),(208,15619477),(64,17007760),(209,17007760),(65,18524639),(210,18524639),(66,20190722),(211,20190722),(67,22031256),(212,22031256),(68,24055411),(213,24055411),(69,26243370),(214,26243370),(70,28628549),(215,28628549),(71,31179036),(216,31179036),(72,33904891),(217,33904891),(73,36810343),(218,36810343),(74,39896412),(219,39896412),(75,43127617),(220,43127617),(76,46510396),(221,46510396),(77,50075134),(222,50075134),(78,53814666),(223,53814666),(79,57729345),(224,57729345),(80,61869860),(225,61869860),(89,251873),(153,251873),(234,251873),(81,66217004),(226,66217004),(82,70784259),(227,70784259),(83,75599472),(228,75599472),(84,80625765),(229,80625765),(85,85675437),(230,85675437),(86,85883403),(231,85883403),(87,28939446),(232,28939446),(88,862526),(233,862526),(145,17007760),(146,18524638),(147,20190640),(148,22029147),(149,23990833),(150,24893461),(151,13443377),(152,862512)]
theorem extra_exact (e:ℕ×ℕ) (h:e∈extra):(classStarts e.1).card=e.2:=by
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact PureRunBoundary29.count45
  · exact PureRunBoundary29.count126
  · exact PureRunBoundary29.count190
  · exact PureRunBoundary30.count46
  · exact PureRunBoundary30.count127
  · exact PureRunBoundary30.count191
  · exact PureRunBoundary31.count47
  · exact PureRunBoundary31.count128
  · exact PureRunBoundary31.count192
  · exact PureRunBoundary32.count48
  · exact PureRunBoundary32.count129
  · exact PureRunBoundary32.count193
  · exact PureRunBoundary33.count49
  · exact PureRunBoundary33.count130
  · exact PureRunBoundary33.count194
  · exact PureRunBoundary34.count50
  · exact PureRunBoundary34.count131
  · exact PureRunBoundary34.count195
  · exact PureRunBoundary35.count51
  · exact PureRunBoundary35.count132
  · exact PureRunBoundary35.count196
  · exact PureRunBoundary36.count52
  · exact PureRunBoundary36.count133
  · exact PureRunBoundary36.count197
  · exact PureRunBoundary37.count53
  · exact PureRunBoundary37.count134
  · exact PureRunBoundary37.count198
  · exact PureRunBoundary38.count54
  · exact PureRunBoundary38.count135
  · exact PureRunBoundary38.count199
  · exact PureRunBoundary39.count55
  · exact PureRunBoundary39.count136
  · exact PureRunBoundary39.count200
  · exact PureRunBoundary40.count56
  · exact PureRunBoundary40.count137
  · exact PureRunBoundary40.count201
  · exact PureRunBoundary41.count57
  · exact PureRunBoundary41.count138
  · exact PureRunBoundary41.count202
  · exact PureRunBoundary42.count58
  · exact PureRunBoundary42.count139
  · exact PureRunBoundary42.count203
  · exact PureRunBoundary43.count59
  · exact PureRunBoundary43.count140
  · exact PureRunBoundary43.count204
  · exact PureRunBoundary44.count60
  · exact PureRunBoundary44.count141
  · exact PureRunBoundary44.count205
  · exact PureRunBoundary45.count61
  · exact PureRunBoundary45.count142
  · exact PureRunBoundary45.count206
  · exact PureRunBoundary46.count62
  · exact PureRunBoundary46.count143
  · exact PureRunBoundary46.count207
  · exact PureRunBoundary47.count63
  · exact PureRunBoundary47.count144
  · exact PureRunBoundary47.count208
  · exact PureRunBoundary48.count64
  · exact PureRunBoundary48.count209
  · exact PureRunBoundary49.count65
  · exact PureRunBoundary49.count210
  · exact PureRunBoundary50.count66
  · exact PureRunBoundary50.count211
  · exact PureRunBoundary51.count67
  · exact PureRunBoundary51.count212
  · exact PureRunBoundary52.count68
  · exact PureRunBoundary52.count213
  · exact PureRunBoundary53.count69
  · exact PureRunBoundary53.count214
  · exact PureRunBoundary54.count70
  · exact PureRunBoundary54.count215
  · exact PureRunBoundary55.count71
  · exact PureRunBoundary55.count216
  · exact PureRunBoundary56.count72
  · exact PureRunBoundary56.count217
  · exact PureRunBoundary57.count73
  · exact PureRunBoundary57.count218
  · exact PureRunBoundary58.count74
  · exact PureRunBoundary58.count219
  · exact PureRunBoundary59.count75
  · exact PureRunBoundary59.count220
  · exact PureRunBoundary60.count76
  · exact PureRunBoundary60.count221
  · exact PureRunBoundary61.count77
  · exact PureRunBoundary61.count222
  · exact PureRunBoundary62.count78
  · exact PureRunBoundary62.count223
  · exact PureRunBoundary63.count79
  · exact PureRunBoundary63.count224
  · exact PureRunBoundary64.count80
  · exact PureRunBoundary64.count225
  · exact starts89
  · exact starts153
  · exact starts234
  · exact AdjacentMaskRow81.exact_count
  · exact (starts_translate_625 (r:=80) (by decide) (by decide)).trans AdjacentMaskRow81.exact_count
  · exact AdjacentMaskRow82.exact_count
  · exact (starts_translate_625 (r:=81) (by decide) (by decide)).trans AdjacentMaskRow82.exact_count
  · exact AdjacentMaskRow83.exact_count
  · exact (starts_translate_625 (r:=82) (by decide) (by decide)).trans AdjacentMaskRow83.exact_count
  · exact AdjacentMaskRow84.exact_count
  · exact (starts_translate_625 (r:=83) (by decide) (by decide)).trans AdjacentMaskRow84.exact_count
  · exact AdjacentMaskRow85.exact_count
  · exact (starts_translate_625 (r:=84) (by decide) (by decide)).trans AdjacentMaskRow85.exact_count
  · exact AdjacentMaskRow86.exact_count
  · exact (starts_translate_625 (r:=85) (by decide) (by decide)).trans AdjacentMaskRow86.exact_count
  · exact AdjacentMaskRow87.exact_count
  · exact (starts_translate_625 (r:=86) (by decide) (by decide)).trans AdjacentMaskRow87.exact_count
  · exact AdjacentMaskRow88.exact_count
  · exact (starts_translate_625 (r:=87) (by decide) (by decide)).trans AdjacentMaskRow88.exact_count
  · exact AdjacentMaskRow145.exact_count
  · exact AdjacentMaskRow146.exact_count
  · exact AdjacentMaskRow147.exact_count
  · exact AdjacentMaskRow148.exact_count
  · exact AdjacentMaskRow149.exact_count
  · exact AdjacentMaskRow150.exact_count
  · exact AdjacentMaskRow151.exact_count
  · exact AdjacentMaskRow152.exact_count
def entries:=certifiedEntries++extra
theorem table_exact (e:ℕ×ℕ) (h:e∈entries):(classStarts e.1).card=e.2:=by
  rcases List.mem_append.mp h with a|b
  · exact certified_exact e a
  · exact extra_exact e b
def lower:Array ℕ:=#[213561,245048,285516,335560,399084,476396,531429,437236,219757,132739,116515,116550,124943,140142,160508,184240,209858,241031,281369,330987,393984,471688,530335,451209,248810,160239,146443,153285,168371,188885,213561,245047,285517,335654,400136,485669,593836,709041,832794,984280,1147140,1327077,1530001,1756332,2003866,2279688,2581434,2910888,3279372,3689628,4159720,4691949,5296734,5958365,6657320,7402489,8196780,9053451,9972357,10957570,12018305,13147463,14343367,15619477,17007760,18524639,20190722,22031256,24055411,26243370,28628549,31179036,33904891,36810343,39896412,43127617,46510396,50075134,53814666,57729345,61869860,66217004,70784259,75599472,80625765,85675437,85883403,28939446,862526,251873,160242,146443,153285,168371,188885,213561,245047,285517,335654,400115,485455,591796,692147,726464,538876,251496,160242,146443,153285,168371,188885,213561,245047,285517,335654,400136,485669,593836,709041,832794,984280,1147140,1327077,1530001,1756332,2003866,2279688,2581434,2910888,3279372,3689628,4159720,4691949,5296734,5958365,6657320,7402489,8196780,9053451,9972357,10957570,12018305,13147463,14343367,15619477,17007760,18524638,20190640,22029147,23990833,24893461,13443377,862512,251873,160242,146443,153285,168371,188885,213561,245047,285517,335654,400115,485455,591796,692147,726464,538876,251496,160242,146443,153285,168371,188885,213561,245047,285517,335654,400136,485669,593836,709041,832794,984280,1147140,1327077,1530001,1756332,2003866,2279688,2581434,2910888,3279372,3689628,4159720,4691949,5296734,5958365,6657320,7402489,8196780,9053451,9972357,10957570,12018305,13147463,14343367,15619477,17007760,18524639,20190722,22031256,24055411,26243370,28628549,31179036,33904891,36810343,39896412,43127617,46510396,50075134,53814666,57729345,61869860,66217004,70784259,75599472,80625765,85675437,85883403,28939446,862526,251873,160242,146443,153285,168371,188885]
private theorem coverage:(List.range 240).all (fun r=>decide ((r,lower[r]!)∈entries ∨ lower[r]! = totals[r]!-totals[(r+239)%240]!))=true:=by decide +kernel
theorem row_lower {r:ℕ} (fit:r<240):lower[r]!≤(classStarts r).card:=by
  rcases of_decide_eq_true (List.all_eq_true.mp coverage r (List.mem_range.mpr fit)) with ok|other
  · exact (table_exact _ ok).ge
  · rw [other];exact class_rise_le_starts fit
theorem table_size:(entries.map Prod.fst).Nodup ∧ entries.length=240 ∧ (entries.map Prod.snd).sum=2840984453:=by decide +kernel
theorem global_lower:2840984453 ≤ startValues.card:=by
  rw [starts_partition]
  have eq:(∑r∈range 240,lower[r]!)=2840984453:=by decide +kernel
  rw [←eq];exact sum_le_sum fun _ h=>row_lower (mem_range.mp h)
private theorem full:(List.range 240).all (fun r=>decide ((r,lower[r]!)∈entries))=true:=by decide +kernel
theorem global_exact:startValues.card=2840984453:=by
  rw [starts_partition]
  calc
    _ = ∑r∈range 240,lower[r]! := by
      apply sum_congr rfl
      intro r hr
      exact table_exact _ (of_decide_eq_true (List.all_eq_true.mp full r (List.mem_range.mpr (mem_range.mp hr))))
    _ = 2840984453 := by decide +kernel
#print axioms global_exact
private theorem complement {a b:ℕ} (h:a+b=31332338304) (runs:b=2840984453):a=28491353851:=by omega
theorem consecutive_pair_count:consecutivePairs.card=28491353851:=complement pair_population global_exact
theorem end_count:endValues.card=2840984453:=boundary_identity.1.trans global_exact
theorem endpoint_sum:(∑n∈endValues,n)=(∑n∈startValues,n)+28491353851:=boundary_identity.2.2.trans (congrArg (fun k=>(∑n∈startValues,n)+k) consecutive_pair_count)
#print axioms consecutive_pair_count
#print axioms end_count
#print axioms endpoint_sum
#print axioms table_exact
#print axioms table_size
#print axioms global_lower
end FourthKernel.RunStatistics.AdjacentColumnCounts240
