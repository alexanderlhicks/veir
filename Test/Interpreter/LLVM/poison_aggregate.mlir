// RUN: veir-interpret %s | filecheck %s
// RUN: CTREE
// NO_CROSS_CHECK: the cross-check scripts read a struct result as integer fields, not a record

// The poison value of a struct is the record of the poison values of its members,
// and the poison value of an array is the tensor of its elements' poison values.
// The empty struct has the empty record.

"builtin.module"() ({
  "func.func"() <{sym_name = "main",
      function_type = () -> (!llvm.struct<(i32, !llvm.array<2 x i8>)>,
        !llvm.array<2 x struct<(i32, i1)>>, !llvm.struct<()>)}> ({
    %s = "llvm.mlir.poison"() : () -> !llvm.struct<(i32, !llvm.array<2 x i8>)>
    %a = "llvm.mlir.poison"() : () -> !llvm.array<2 x struct<(i32, i1)>>
    %e = "llvm.mlir.poison"() : () -> !llvm.struct<()>
    "func.return"(%s, %a, %e)
      : (!llvm.struct<(i32, !llvm.array<2 x i8>)>, !llvm.array<2 x struct<(i32, i1)>>,
        !llvm.struct<()>) -> ()
  }) : () -> ()
}) : () -> ()

// CHECK: #[{poison,tensor<2>[poison,poison]}, tensor<2>[{poison,poison},{poison,poison}], {}]
