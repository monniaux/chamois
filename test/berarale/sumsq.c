int main(double* x, int len) {
    double s = 0.;
    for (int i = 0; i < len; i++) s += x[i]*x[i];
    return s;
}
