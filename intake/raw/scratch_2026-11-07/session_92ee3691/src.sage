import inspect
M3 = BrandtModule(167, 3)
print(inspect.getsource(M3._degeneracy_raising_matrix))
print(inspect.getsource(M3._degeneracy_lowering_matrix))
