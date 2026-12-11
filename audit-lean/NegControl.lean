import Mathlib
-- Must FAIL to elaborate: checks that the workflow really reports errors.
theorem AuditNeg.bad : (2 : ℕ) + 2 = 5 := by norm_num
