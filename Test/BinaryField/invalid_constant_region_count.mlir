// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.constant: Expected 0 region(s)
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = 1 : i8}> ({
  }) : () -> !binary_field.elem<8, 0x1b>
}) : () -> ()
