/*=============================================================================
    Copyright (c) 2010 Tim Blechmann

    Use, modification and distribution is subject to the Boost Software
    License, Version 1.0. (See accompanying file LICENSE_1_0.txt or copy at
    http://www.boost.org/LICENSE_1_0.txt)
=============================================================================*/

#define BOOST_TEST_MAIN
#include <boost/test/unit_test.hpp>

#include <cstring>
#include <iterator>
#include <memory>

#include <boost/heap/fibonacci_heap.hpp>

#include "common_heap_tests.hpp"
#include "merge_heap_tests.hpp"
#include "mutable_heap_tests.hpp"
#include "stable_heap_tests.hpp"

template < bool stable, bool constant_time_size >
void run_fibonacci_heap_test( void )
{
    typedef boost::heap::fibonacci_heap< int,
                                         boost::heap::stable< stable >,
                                         boost::heap::compare< std::less< int > >,
                                         boost::heap::allocator< std::allocator< int > >,
                                         boost::heap::constant_time_size< constant_time_size > >
        pri_queue;

    BOOST_CONCEPT_ASSERT( (boost::heap::MutablePriorityQueue< pri_queue >));
    BOOST_CONCEPT_ASSERT( (boost::heap::MergablePriorityQueue< pri_queue >));

    run_common_heap_tests< pri_queue >();
    run_iterator_heap_tests< pri_queue >();
    run_copyable_heap_tests< pri_queue >();
    run_moveable_heap_tests< pri_queue >();

    run_merge_tests< pri_queue >();

    run_mutable_heap_tests< pri_queue >();
    run_ordered_iterator_tests< pri_queue >();

    if ( stable ) {
        typedef boost::heap::fibonacci_heap< q_tester,
                                             boost::heap::stable< stable >,
                                             boost::heap::constant_time_size< constant_time_size > >
            stable_pri_queue;
        run_stable_heap_tests< stable_pri_queue >();
    }

    typedef boost::heap::fibonacci_heap< int,
                                         boost::heap::stable< stable >,
                                         boost::heap::compare< std::less< int > >,
                                         boost::heap::allocator< boost::container::pmr::polymorphic_allocator< int > >,
                                         boost::heap::constant_time_size< constant_time_size > >
        pmr_pri_queue;

    pri_queue_test_stateful_allocator< pmr_pri_queue >();
}

BOOST_AUTO_TEST_CASE( fibonacci_heap_test )
{
    run_fibonacci_heap_test< true, false >();
    run_fibonacci_heap_test< true, true >();

    run_fibonacci_heap_test< false, false >();
    run_fibonacci_heap_test< false, true >();

    RUN_EMPLACE_TEST( fibonacci_heap );
}

BOOST_AUTO_TEST_CASE( fibonacci_heap_compare_lookup_test )
{
    typedef boost::heap::
        fibonacci_heap< int, boost::heap::compare< less_with_T >, boost::heap::allocator< std::allocator< int > > >
            pri_queue;
    run_common_heap_tests< pri_queue >();
}


BOOST_AUTO_TEST_CASE( fibonacci_heap_leak_test )
{
    typedef boost::heap::fibonacci_heap< std::shared_ptr< int > > pri_queue;
    run_leak_check_test< pri_queue >();
}

// Fills the memory it returns, so that a member without an initializer has an invalid value.
template < typename T >
struct filling_allocator
{
    typedef T value_type;

    filling_allocator() = default;

    template < typename U >
    filling_allocator( filling_allocator< U > const& )
    {}

    T* allocate( std::size_t n )
    {
        T* ret = std::allocator< T >().allocate( n );
        std::memset( static_cast< void* >( ret ), 0xff, n * sizeof( T ) );
        return ret;
    }

    void deallocate( T* p, std::size_t n )
    {
        std::allocator< T >().deallocate( p, n );
    }
};

// Sanitizers report the use of an uninitialized node member.
BOOST_AUTO_TEST_CASE( fibonacci_heap_copy_increase_test )
{
    typedef boost::heap::fibonacci_heap< int, boost::heap::allocator< filling_allocator< int > > > pri_queue;

    pri_queue q;
    fill_q( q, make_test_data( 2 * test_size + 1 ) );
    q.pop(); // consolidates the roots into trees

    for ( int i = 0; i != 2 * test_size; ++i ) {
        pri_queue           r( q );
        pri_queue::iterator it = r.begin();
        std::advance( it, i );

        r.increase( pri_queue::s_handle_from_iterator( it ), 4 * test_size );
        BOOST_REQUIRE_EQUAL( r.top(), 4 * test_size );
        BOOST_REQUIRE_EQUAL( r.size(), q.size() );
    }
}

template < bool stable, bool constant_time_size >
void run_fibonacci_heap_throwing_value_test( void )
{
    typedef boost::heap::fibonacci_heap< throwing_value,
                                         boost::heap::stable< stable >,
                                         boost::heap::constant_time_size< constant_time_size >,
                                         boost::heap::allocator< counting_allocator< throwing_value > > >
        pri_queue;

    run_throwing_value_tests< pri_queue >();
}

BOOST_AUTO_TEST_CASE( fibonacci_heap_throwing_value_test )
{
    run_fibonacci_heap_throwing_value_test< false, false >();
    run_fibonacci_heap_throwing_value_test< false, true >();
    run_fibonacci_heap_throwing_value_test< true, false >();
    run_fibonacci_heap_throwing_value_test< true, true >();
}

BOOST_AUTO_TEST_CASE( fibonacci_heap_edge_cases )
{
    typedef boost::heap::fibonacci_heap< int > pri_queue;
    run_common_edge_case_tests< pri_queue >();
    run_ordered_iterator_edge_case_tests< pri_queue >();
    run_merge_edge_case_tests< pri_queue >();
    run_mutable_heap_edge_case_tests< pri_queue >();
}

BOOST_AUTO_TEST_CASE( fibonacci_heap_stable_edge_cases )
{
    typedef boost::heap::fibonacci_heap< q_tester, boost::heap::stable< true > > stable_queue;
    run_stable_heap_edge_case_tests< stable_queue >();
}
