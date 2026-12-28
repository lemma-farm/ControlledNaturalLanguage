import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
#check intermediate_value_Ioo
#check intermediate_value_Ioo'
#check ContinuousOn.sub
theorem currentSmoke (x y : ℝ) (h : x < y) : x - y < 0 := sub_neg.mpr h
#print axioms currentSmoke
