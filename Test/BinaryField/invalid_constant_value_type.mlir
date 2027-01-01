// RUN: not veir-opt %s 2>&1 | filecheck %s

// CHECK: Error verifying input program: binary_field.constant: Expected 'value' to have type i8, but found i16 instead
"builtin.module"() ({
  %0 = "binary_field.constant"() <{"value" = 300 : i16}> : () -> !binary_field.elem<8, 0x1b>
}) : () -> ()
